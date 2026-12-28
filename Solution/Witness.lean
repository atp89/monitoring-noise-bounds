module
public import Solution.Information
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace NoiseBounds
open Joined
set_option autoImplicit false
set_option maxHeartbeats 4800000

noncomputable def balanced (w : ℝ) : Cell :=
  ⟨w,w,0,0,1/w,1/w,(w+1/w)/2⟩

theorem balancedGood (w : ℝ) (hw : 0 < w) : Good (balanced w) := by
  unfold Good Gains.spectrum
  dsimp [balanced]
  have z : 1/w*w=1 := div_mul_cancel₀ _ hw.ne'
  exact ⟨by positivity,hw,hw,by linarith,by linarith,by ring⟩

theorem erasure (a : ℝ) (lo : 0 ≤ a) (hi : a ≤ 1) :
    ∃ (p q : ℕ → ℝ) (s t : ℕ → Cell),
      (∀ i ∈ [0,1,2], 0 ≤ p i ∧ 0 ≤ q i ∧ Zero (s i) (t i) 4) ∧
      ([0,1,2].map p).sum=1 ∧ ([0,1,2].map q).sum=1 ∧
      (([0,1,2] : List ℕ).map (fun i => min (p i) (q i))).sum=a ∧
      Reads [0,1,2] p s (1+a/4) ∧ Reads [0,1,2] q t (1+a/4) := by
  let p : ℕ → ℝ := fun i => if i=0 then a else if i=1 then 1-a else 0
  let q : ℕ → ℝ := fun i => if i=0 then a else if i=2 then 1-a else 0
  let w : ℕ → ℝ := fun i => if i=0 then 1/2 else if i=1 then 1 else 1/4
  let s := fun i => balanced (w i)
  let t := fun i => balanced (4*w i)
  have f : 0 ≤ 1-a := sub_nonneg.mpr hi
  refine ⟨p,q,s,t,?_,?_,?_,?_,?_,?_⟩
  · intro i _
    have h : 0 < w i := by unfold w; split_ifs <;> norm_num
    refine ⟨?_,?_,balancedGood _ h,balancedGood _ (by positivity),rfl,rfl,rfl,rfl⟩
    · unfold p; split_ifs <;> first | assumption | exact le_rfl
    · unfold q; split_ifs <;> first | assumption | exact le_rfl
  · norm_num [p]
  · norm_num [q]
  · norm_num [p,q,min_eq_right f,min_eq_left f]
  · refine ⟨by positivity,?_⟩
    norm_num [weighted,p,s,w,balanced,A,B,C]; ring
  · refine ⟨by positivity,?_⟩
    norm_num [weighted,q,t,w,balanced,A,B,C]; ring

noncomputable def unitCell (w : ℝ) : Cell :=
  ⟨w,w,w,w,w+1/w,w+1/w,Real.sqrt (1+1/(4*w^2))⟩

theorem unitGood (w : ℝ) (hw : 0 < w) : Good (unitCell w) := by
  have n : 0 < 1+1/(4*w^2) := by positivity
  unfold Good Gains.spectrum
  dsimp [unitCell]
  have l : 1 ≤ (w+1/w)*w-w^2 := by rw [add_mul,div_mul_cancel₀ _ hw.ne']; linarith
  refine ⟨Real.sqrt_nonneg _,hw,hw,l,l,?_⟩
  rw [Real.sq_sqrt n.le]
  field_simp
  ring

theorem unitLow (w : ℝ) (hw : 12 ≤ w) : (unitCell w).N ≤ 1001/1000 := by
  have hp : 0 < w := by linarith
  apply Product.scalar _ _ (by norm_num)
  dsimp [unitCell]
  rw [Real.sq_sqrt (by positivity)]
  have l : 1/(4*w^2) ≤ 1/576 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  linarith

end NoiseBounds
