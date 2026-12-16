module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.PSeries

/-!
# Abel averaging for prime perturbations

Lemma 2.1 of Brice Pouly, DOI 10.5281/zenodo.23018445.
We index terms from one, so entry zero of the input is never read.
The identity and the limit hold in any real normed space, without a
separate boundedness assumption or a completeness assumption.
-/
open Finset Filter Asymptotics
open scoped Topology
noncomputable section
namespace PrimePerturbations
@[expose] public section

def weight (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
def mass (n : ℕ) : ℝ := ∑ i ∈ range n, weight i

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def average (b : ℕ → E) (n : ℕ) : E :=
  (n : ℝ)⁻¹ • ∑ i ∈ range n, b (i + 1)

def logarithmic (b : ℕ → E) (n : ℕ) : E :=
  (mass n)⁻¹ • ∑ i ∈ range n, weight i • b (i + 1)

theorem weight_pos (i : ℕ) : 0 < weight i := by
  unfold weight
  positivity

theorem mass_pos {n : ℕ} (hn : 0 < n) : 0 < mass n :=
  sum_pos (fun i _ => weight_pos i) (nonempty_range_iff.mpr hn.ne')

theorem mass_split (n : ℕ) :
    mass (n + 1) = 1 + ∑ i ∈ range n, weight (i + 1) := by
  rw [mass, sum_range_succ', add_comm]
  simp [weight]

/-- The coefficient at the last index is positive and the earlier coefficients
are positive. Their sum is one, including the case of a single observation. -/
theorem coefficients (n : ℕ) :
    0 < (mass (n+1))⁻¹ ∧
    (∀ i : ℕ, 0 < weight (i+1) / mass (n+1)) ∧
    (mass (n+1))⁻¹ + ∑ i ∈ range n, weight (i+1) / mass (n+1) = 1 := by
  have hm := mass_pos (Nat.succ_pos n)
  refine ⟨inv_pos.mpr hm, fun i => div_pos (weight_pos _) hm, ?_⟩
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← one_add_mul, ← mass_split, mul_inv_cancel₀ hm.ne']

theorem scale_average (b : ℕ → E) (n : ℕ) :
    (n : ℝ) • average b n = ∑ i ∈ range n, b (i + 1) := by
  by_cases h : n = 0
  · simp [h]
  rw [average, smul_smul, mul_inv_cancel₀ (by exact_mod_cast h), one_smul]

theorem abel_step (b : ℕ → E) (n : ℕ) :
    weight n • b (n+1) = average b (n+1) - average b n + weight n • average b n := by
  have eq := scale_average b (n+1)
  rw [sum_range_succ, ← scale_average, Nat.cast_succ] at eq
  have hm : weight n * ((n:ℝ) + 1) = 1 := by
    rw [weight, div_mul_cancel₀ _ (by positivity)]
  have hx : weight n * (n:ℝ) = 1 - weight n := by
    rw [mul_add, mul_one] at hm
    exact eq_sub_of_add_eq hm
  rw [show b (n+1) = ((n:ℝ)+1) • average b (n+1) - (n:ℝ) • average b n from
    (eq_sub_iff_add_eq.mpr (by rw [eq, add_comm])), smul_sub, smul_smul,
    smul_smul, hm, hx, sub_smul, one_smul, one_smul, sub_sub_eq_add_sub]
  rw [add_sub_right_comm]

theorem abel_sum (b : ℕ → E) (n : ℕ) :
    ∑ i ∈ range n, weight i • b (i+1) =
      average b n + ∑ i ∈ range n, weight i • average b i := by
  induction n with
  | zero => simp [average]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih, abel_step]
    abel

/-- In the paper's convention the last index is `n+1`. -/
theorem abel_identity (b : ℕ → E) (n : ℕ) :
    logarithmic b (n+1) = (mass (n+1))⁻¹ •
      (average b (n+1) + ∑ i ∈ range n, weight (i+1) • average b (i+1)) := by
  rw [logarithmic, abel_sum, sum_range_succ']
  simp [average]

theorem mass_tendsto : Tendsto mass atTop atTop :=
  Real.tendsto_sum_range_one_div_nat_succ_atTop

/-- A positive weighted averaging lemma. The total weight may grow arbitrarily
slowly and the weights need not be decreasing. -/
theorem weighted_limit {w : ℕ → ℝ} (hw : 0 ≤ w)
    (hdiv : Tendsto (fun n => ∑ i ∈ range n, w i) atTop atTop)
    {u : ℕ → E} {x : E} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => (∑ i ∈ range n, w i)⁻¹ • ∑ i ∈ range n, w i • u i)
      atTop (𝓝 x) := by
  have ho := (isBigO_refl w atTop).smul_isLittleO
    ((isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hu))
  have h : (fun i => w i • (u i - x)) =o[atTop] w := by
    simpa only [smul_eq_mul, mul_one] using ho
  have hs := h.sum_range hw hdiv
  rw [← tendsto_sub_nhds_zero_iff, ← isLittleO_one_iff ℝ]
  apply ((isBigO_refl (fun n => (∑ i ∈ range n, w i)⁻¹) atTop).smul_isLittleO hs).congr' _ _
  · filter_upwards [hdiv.eventually (eventually_gt_atTop 0)] with n hn
    change 0 < ∑ i ∈ range n, w i at hn
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, smul_smul, inv_mul_cancel₀ hn.ne', one_smul]
  · filter_upwards [hdiv.eventually (eventually_gt_atTop 0)] with n hn
    change 0 < ∑ i ∈ range n, w i at hn
    rw [smul_eq_mul, inv_mul_cancel₀ hn.ne']

theorem logarithmic_limit {b : ℕ → E} {x : E} (h : Tendsto (average b) atTop (𝓝 x)) :
    Tendsto (logarithmic b) atTop (𝓝 x) := by
  have h₁ := (tendsto_inv_atTop_zero.comp mass_tendsto).smul h
  have h₂ := weighted_limit (w := weight) (fun i => (weight_pos i).le) mass_tendsto h
  rw [zero_smul] at h₁
  have ha := h₁.add h₂
  rw [zero_add] at ha
  refine ha.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, logarithmic, abel_sum, smul_add, mass]

end
end PrimePerturbations
