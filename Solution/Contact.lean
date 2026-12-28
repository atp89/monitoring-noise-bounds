module
public import Solution.Settings

@[expose] public section
namespace NoiseBounds
set_option autoImplicit false
set_option maxHeartbeats 5500000

/-- Solve for the positive squared intercept using the positive quadratic root. -/
theorem intercept (E : ℝ) (he : 0 < E) (es : 52325*E^2 ≤ 464) :
    ∃ s : ℝ, 0 < s ∧ 5*s ≤ 2 ∧ 4*s^2*(1+s^2)=E^2*(81+17*s^2) := by
  let d := Real.sqrt (16+1160*E^2+289*E^4)
  have ds : d^2=16+1160*E^2+289*E^4 := Real.sq_sqrt (by positivity)
  have dp : 0 ≤ d := Real.sqrt_nonneg _
  let t := (d-4+17*E^2)/8
  have pos : 0 < t := by
    have low : 4 < d := by
      by_contra! h
      linarith only [ds, mul_nonneg (show 0 ≤ 4+d by positivity) (sub_nonneg.mpr h),
        sq_pos_of_pos he,show 0 ≤ E^4 by positivity]
    dsimp [t]
    linarith only [low,sq_nonneg E]
  have eq : 4*t*(1+t)=E^2*(81+17*t) := by
    dsimp [t]
    linarith only [ds]
  have b : t ≤ 4/25 := by
    by_contra! h
    linarith only [eq,h,sq_nonneg (t-4/25),
      mul_le_mul_of_nonneg_right es (show 0 ≤ 81+17*t by positivity)]
  refine ⟨Real.sqrt t,Real.sqrt_pos.2 pos,?_,?_⟩
  · apply Frontier.upper _ _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt pos.le]
    linarith only [b]
  · rwa [Real.sq_sqrt pos.le]

theorem parameters (E : ℝ) (he : 0 < E) (es : 52325*E^2 ≤ 464) :
    ∃ s U Z : ℝ, 0 < s ∧ 5*s ≤ 2 ∧ 0 < Z ∧ 16*s*U=9*(1+s^2) ∧
      4*(U^2-Z^2)=1+s^2 ∧ 8*E*Z=1+s^2 ∧ optimum E=8*Z+E := by
  obtain ⟨s,hs,small,eq⟩ := intercept E he es
  let U := 9*(1+s^2)/(16*s)
  let Z := (1+s^2)/(8*E)
  have hz : 0 < Z := by dsimp [Z]; positivity
  have hc : 8*E*Z=1+s^2 := by dsimp [Z]; field_simp
  refine ⟨s,U,Z,hs,small,hz,?_,?_,hc,?_⟩
  · dsimp [U]; field_simp
  · dsimp [U,Z]
    field_simp
    nlinarith only [eq,congrArg (fun t : ℝ => s^2*t) eq]
  · have sign : 0 ≤ 4+8*s^2-17*E^2 := by linarith only [es,sq_nonneg s]
    have id : 16+1160*E^2+289*E^4=(4+8*s^2-17*E^2)^2 := by linarith only [eq]
    unfold optimum
    rw [id,Real.sqrt_sq sign]
    apply (div_eq_iff (show (8:ℝ)*E ≠ 0 by positivity)).mpr
    linarith only [hc]

theorem attainAll (s U Z E : ℝ) (hz : 0 < Z)
    (a : 16*s*U=9*(1+s^2)) (b : 4*(U^2-Z^2)=1+s^2) (c : 8*E*Z=1+s^2) :
    Feasible Window false E (8*Z+E) := by
  apply windowWitness Z s U E false _ hz (by simp)
  · intro k lo hi
    have j := congrArg (fun t : ℝ => k^2*t) b
    have l := congrArg (fun t : ℝ => k*t) a
    have m := congrArg (fun t : ℝ => k*t) c
    unfold Frontier.F
    constructor
    · linarith only [j,l,m,mul_nonneg (show 0 ≤ 1+s^2 by positivity) (sq_nonneg (k-2))]
    · linarith only [j,l,m,mul_nonneg (show 0 ≤ 1+s^2 by positivity)
        (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi))]
  · rw [(Meter.contact4 s U Z E a b c).2.2,mul_div_cancel_right₀ _ (show (4:ℝ)*Z ≠ 0 by positivity)]
    ring
end NoiseBounds
