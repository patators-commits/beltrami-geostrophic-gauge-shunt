module

public import BeltramiGeostrophicShunt.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace BeltramiGeostrophicShunt

noncomputable section

theorem beltrami : BeltramiKernel := by
  intro u c
  apply Prod.ext
  · dsimp [cross3, scale3]
    ring
  · apply Prod.ext <;> dsimp [cross3, scale3] <;> ring

theorem dot_sub_scale (v L k : V3) (c : ℝ) :
    dot3 v (sub3 L (scale3 c k)) =
      dot3 v L - c * dot3 v k := by
  dsimp [dot3, sub3, scale3]
  ring

theorem hodge : HodgeTransfer := by
  intro k L
  refine ⟨?_, ?_, ?_⟩
  · unfold Jsol
    rw [dot_sub_scale]
    by_cases h : dot3 k k = 0
    · rw [h, mul_zero, sub_zero]
      unfold dot3 at h ⊢
      have first_zero (a b c : ℝ)
          (he : a * a + b * b + c * c = 0) : a = 0 := by
        have ha : a * a = 0 := by
          nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
        exact (mul_eq_zero.mp ha).elim id id
      have hx := first_zero k.1 k.2.1 k.2.2 h
      have hy := first_zero k.2.1 k.1 k.2.2 (by linarith)
      have hz := first_zero k.2.2 k.1 k.2.1 (by linarith)
      simp [hx, hy, hz]
    · rw [div_mul_cancel₀ _ h, sub_self]
  · unfold Jsol
    generalize dot3 k L / dot3 k k = r
    apply Prod.ext
    · dsimp [cross3, sub3, scale3]
      ring
    · apply Prod.ext <;> dsimp [cross3, sub3, scale3] <;> ring
  · intro v hv
    unfold Jsol
    rw [dot_sub_scale, hv, mul_zero, sub_zero]

theorem geostrophic : GeostrophicKernel := by
  intro f hf P x y
  have hi : f * (1 / f) = 1 := by
    rw [one_div, mul_inv_cancel₀ hf]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change f * (-(1 / f) * (gradP P x y).2) =
      -(gradP P x y).2
    rw [← mul_assoc, mul_neg, hi, neg_one_mul]
  · change f * ((1 / f) * (gradP P x y).1) =
      (gradP P x y).1
    rw [← mul_assoc, hi, one_mul]
  · dsimp [dot2, geo]
    ring
  · intro U
    dsimp [dot2, ageo, sub2, neg2, geo]
    ring
  · intro pyx pxy hyx hxy hm
    have hx : HasDerivAt (fun t => (geo f P t y).1)
        (-(1 / f) * pyx) x :=
      hyx.const_mul (-(1 / f))
    have hy : HasDerivAt (fun t => (geo f P x t).2)
        ((1 / f) * pxy) y :=
      hxy.const_mul (1 / f)
    constructor
    · unfold div2
      rw [hx.deriv, hy.deriv, hm]
      ring
    · intro U ux vy hu hv
      have hax : HasDerivAt (fun t => (ageo f P U t y).1)
          (ux - (-(1 / f) * pyx)) x :=
        hu.sub hx
      have hay : HasDerivAt (fun t => (ageo f P U x t).2)
          (vy - (1 / f) * pxy) y :=
        hv.sub hy
      unfold div2
      rw [hax.deriv, hay.deriv, hu.deriv, hv.deriv, hm]
      ring

def ramp (f a : ℝ) : Pressure :=
  fun x _ => (f * a) * x

theorem ramp_grad (f a x y : ℝ) :
    gradP (ramp f a) x y = (f * a, 0) := by
  have hx : HasDerivAt (fun t : ℝ => (f * a) * t) (f * a) x := by
    simpa only [mul_one] using
      (hasDerivAt_id' x).const_mul (f * a)
  have hy : HasDerivAt (fun _ : ℝ => (f * a) * x) 0 y :=
    hasDerivAt_const y ((f * a) * x)
  apply Prod.ext
  · exact hx.deriv
  · exact hy.deriv

theorem unbounded_energy : UnboundedEnergy := by
  intro M c f hf
  let a : ℝ := M + 1
  have ha : M < a * a / 2 := by
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    dsimp [a]
    nlinarith [sq_nonneg M]
  refine ⟨(a, 0, 0), ramp f a, ?_, beltrami (a, 0, 0) c, ?_⟩
  · simpa only [dot3, zero_mul, add_zero] using ha
  · intro x y
    have hw : geo f (ramp f a) x y = (0, a) := by
      unfold geo
      rw [ramp_grad]
      change (-(1 / f) * 0, (1 / f) * (f * a)) = ((0 : ℝ), a)
      rw [mul_zero, ← mul_assoc, div_mul_cancel₀ _ hf, one_mul]
    have hyx : HasDerivAt
        (fun t => (gradP (ramp f a) t y).2) 0 x := by
      simp only [ramp_grad]
      exact hasDerivAt_const x (0 : ℝ)
    have hxy : HasDerivAt
        (fun t => (gradP (ramp f a) x t).1) 0 y := by
      simp only [ramp_grad]
      exact hasDerivAt_const y (f * a)
    obtain ⟨_, _, hwork, _, hdiv⟩ :=
      geostrophic f hf (ramp f a) x y
    refine ⟨?_, hwork, (hdiv 0 0 hyx hxy rfl).1, hyx, hxy⟩
    rw [hw]
    simpa only [dot2, zero_mul, zero_add] using ha

/-- Unified Beltrami and geostrophic annihilation with exact shunt transfer. -/
theorem unified_shunt :
    BeltramiKernel ∧ HodgeTransfer ∧ GeostrophicKernel ∧ UnboundedEnergy :=
  ⟨beltrami, hodge, geostrophic, unbounded_energy⟩

end

end BeltramiGeostrophicShunt
