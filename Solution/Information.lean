module
public import Solution.Joined

@[expose] public section
namespace NoiseBounds
open Joined
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem scalarCost (s t : Cell) (R : ℝ) (hr : 0 < R) (h : Zero s t R) :
    ∃ w : ℝ, 0 < w ∧ w^2+1 ≤ 2*w*s.N ∧ (R*w)^2+1 ≤ 2*(R*w)*t.N := by
  obtain ⟨l,d,x,y,e,f⟩ := h
  let z := Real.sqrt (s.x*s.y)
  have pos := mul_pos l.2.1 l.2.2.1
  have hz : 0 < z := Real.sqrt_pos.2 pos
  have eq : z^2=s.x*s.y := Real.sq_sqrt pos.le
  let r := Real.sqrt (Real.sqrt ((1+s.e^2)*(1+s.f^2)))
  have hp : 0 < r := by dsimp [r]; positivity
  have gram : (r^2)^2=(1+s.e^2)*(1+s.f^2) := by
    dsimp [r]
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  let w := z/r
  have wp : 0 < w := div_pos hz hp
  have link : z=r*w := by dsimp [w]; field_simp
  have right := d.2
  rw [x,y,e,f] at right
  refine ⟨w,wp,Fidelity.reduce _ _ _ _ _ _ wp l.1 hp link gram ?_,
    Fidelity.reduce (R*z) s.e s.f t.N r (R*w) (by positivity) d.1 hp (by rw [link];ring) gram ?_⟩
  · exact Gains.localLoss _ _ _ _ _ 0 0 s.p s.q _ hz eq (by simpa using l.2)
  · exact Gains.localLoss (R*s.x) (R*s.y) (R*z) _ _ 0 0 t.p t.q _ (by positivity)
      (by rw [mul_pow,eq];ring) (by simpa using right)

variable {ι : Type}
theorem sumScale (L : List ι) (a : ℝ) (f : ι → ℝ) :
    (L.map (fun i => a*f i)).sum=a*(L.map f).sum := by
  induction L with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]

theorem sumAdd (L : List ι) (p q : ι → ℝ) :
    (L.map (fun i => p i+q i)).sum=(L.map p).sum+(L.map q).sum := by
  induction L with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ring

theorem rootCost (L : List ι) (p q : ι → ℝ) (s t : ι → Cell) (R X Y M : ℝ)
    (hr : 0 < R) (h : ∀ i ∈ L, 0 ≤ p i ∧ 0 ≤ q i ∧ Zero (s i) (t i) R)
    (p1 : (L.map p).sum=1) (q1 : (L.map q).sum=1)
    (rx : Reads L p s X) (ry : Reads L q t Y) (mx : X ≤ M) (my : Y ≤ M) :
    4*R+(R-1)^2*(L.map (fun i => Real.sqrt (p i*q i))).sum^2 ≤ 4*R*M^2 := by
  let u := Real.sqrt R
  have hu : 0 < u := Real.sqrt_pos.2 hr
  have us : u^2=R := Real.sq_sqrt hr.le
  have H := Fidelity.finite L (fun i => u*(p i+q i))
    (fun i => (R-1)*Real.sqrt (p i*q i))
    (fun i => u*(p i*(s i).N+q i*(t i).N)) (by
      intro i hi
      obtain ⟨a,b,c⟩ := h i hi
      obtain ⟨w,hw,l,d⟩ := scalarCost _ _ R hr c
      exact ⟨mul_nonneg hu.le (add_nonneg (mul_nonneg a c.1.1) (mul_nonneg b c.2.1.1)),
        Fidelity.weighted _ _ _ _ _ _ _ _ a b hr hw l d us (Real.sq_sqrt (mul_nonneg a b)).le⟩)
  rw [sumScale L u (fun i => p i*(s i).N+q i*(t i).N),
      sumScale L u (fun i => p i+q i),sumScale L (R-1),sumAdd L p q,p1,q1,
      show (1:ℝ)+1=2 by norm_num,sumAdd L (fun i => p i*(s i).N) (fun i => q i*(t i).N)] at H
  have a := mix L p s X (fun i hi => ⟨(h i hi).1,(h i hi).2.2.1⟩) rx
  have b := mix L q t Y (fun i hi => ⟨(h i hi).2.1,(h i hi).2.2.2.1⟩) ry
  unfold weighted at a b
  exact Fidelity.limit _ _ _ _ _ hr us (nonneg_of_mul_nonneg_right H.1 hu)
    (by linarith only [a,b,mx,my]) H.2

theorem maxIdentity (L : List ι) (p q : ι → ℝ) :
    (L.map (fun i => max (p i) (q i))).sum + (L.map (fun i => min (p i) (q i))).sum =
    (L.map p).sum+(L.map q).sum := by
  induction L with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases le_total (p i) (q i) with h|h
    · rw [max_eq_right h,min_eq_left h]; linarith only [ih]
    · rw [max_eq_left h,min_eq_right h]; linarith only [ih]
end NoiseBounds
