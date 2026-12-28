module
public import Solution.Gains

@[expose] public section

namespace Fidelity
set_option maxHeartbeats 4500000
-- r² = sqrt((1+a²)(1+b²)). The effective power w is z/r.
theorem reduce (z a b n r w : ℝ) (hw : 0 < w) (hn : 0 ≤ n) (hr : 0 < r)
    (link : z=r*w) (gram : (r^2)^2=(1+a^2)*(1+b^2))
    (h : Gains.loss a b 0 0 z ≤ (4*n^2-4)*z^2) :
    w^2+1 ≤ 2*w*n := by
  have one : 1 ≤ r^2 := Product.scalar _ _ (by positivity)
    (by linarith only [gram,sq_nonneg a,sq_nonneg b,sq_nonneg (a*b)])
  have mix : 1+a*b ≤ r^2 := Product.scalar _ _ (by positivity)
    (by linarith only [gram,sq_nonneg (a-b)])
  unfold Gains.loss at h
  rw [link] at h
  apply Product.scalar _ _ (by positivity)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  have f := mul_nonneg (sub_nonneg.mpr one) (sq_nonneg (w^2-1))
  have g := mul_nonneg (sub_nonneg.mpr mix) (sq_nonneg w)
  linarith only [h,gram,mul_le_mul_of_nonneg_left f (sq_nonneg r),
      mul_le_mul_of_nonneg_left g (sq_nonneg r)]

-- Per-label inequality for a shared control, written with no divisions.
theorem weighted (p q R w n m u v : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 < R) (hw : 0 < w)
    (h : w^2+1 ≤ 2*w*n) (k : (R*w)^2+1 ≤ 2*(R*w)*m)
    (hu : u^2=R) (hv : v^2 ≤ p*q) :
    (u*(p+q))^2+((R-1)*v)^2 ≤ (u*(p*n+q*m))^2 := by
  have H : (R*p+R^2*q)*w^2+(R*p+q) ≤ 2*R*w*(p*n+q*m) := by
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ R*p by positivity),
      mul_le_mul_of_nonneg_left k hq]
  have pos : 0 ≤ (R*p+R^2*q)*w^2+(R*p+q) := by positivity
  have g := mul_self_le_mul_self pos H
  rw [mul_pow u,mul_pow u,hu]
  apply le_of_mul_le_mul_left _ (show 0 < 4*R*w^2 by positivity)
  have c := mul_le_mul_of_nonneg_left hv (show 0 ≤ 4*R*w^2*(R-1)^2 by positivity)
  linarith only [g,c,sq_nonneg ((R*p+R^2*q)*w^2-(R*p+q))]

theorem combine (x y z a b c : ℝ) (hz : 0 ≤ z) (hc : 0 ≤ c)
    (h : x^2+y^2 ≤ z^2) (k : a^2+b^2 ≤ c^2) :
    (x+a)^2+(y+b)^2 ≤ (z+c)^2 := by
  have d : (x*a+y*b)^2 ≤ (z*c)^2 := by
    linarith only [mul_le_mul h k (by positivity) (sq_nonneg _),sq_nonneg (x*b-y*a)]
  linarith only [h,k,Product.scalar _ _ (mul_nonneg hz hc) d]

theorem finite {α : Type} (L : List α) (x y z : α → ℝ)
    (H : ∀ i ∈ L, 0 ≤ z i ∧ (x i)^2+(y i)^2 ≤ (z i)^2) :
    0 ≤ (L.map z).sum ∧ (L.map x).sum^2+(L.map y).sum^2 ≤ (L.map z).sum^2 := by
  induction L with
  | nil => simp
  | cons i l ih =>
    obtain ⟨s,t⟩ := H i (by simp)
    obtain ⟨a,b⟩ := ih (fun j q => H j (by simp [q]))
    simp only [List.map_cons,List.sum_cons]
    exact ⟨add_nonneg s a,combine _ _ _ _ _ _ s a t b⟩

theorem limit (R u f X m : ℝ) (hr : 0 < R) (hu : u^2=R)
    (hx : 0 ≤ X) (hm : X ≤ 2*m)
    (c : (u*2)^2+((R-1)*f)^2 ≤ (u*X)^2) :
    4*R+(R-1)^2*f^2 ≤ 4*R*m^2 := by
  rw [mul_pow u,mul_pow u,hu] at c
  linarith only [c,mul_le_mul_of_nonneg_left (mul_self_le_mul_self hx hm) hr.le]

end Fidelity
