module
public import Solution.Contact

@[expose] public section
namespace NoiseBounds
set_option autoImplicit false
set_option maxHeartbeats 6000000

/-- Eliminate an arbitrary mismatch of the local cross terms. -/
theorem squeezeCross (w e f V E : ℝ) (hw : 0 < w) (he : 0 < E)
    (h : Assembly.AtCap w e f V E) (small : E*w ≤ 2) :
    let r := (e+f)/2;
    -E*w ≤ Frontier.F r w ∧ Frontier.F r w ≤ E*w ∧ w^2+1+r^2 ≤ V*w := by
  obtain ⟨x,y,p,q,d,hx,hy,eq,l,r,D,T,c⟩ := h
  have P := Product.squeeze x y w p q e f d V hx hy hw eq l r D T
  let a := (e+f)/2
  let b := (e-f)/2
  let F := 1+a^2-w^2
  have A : 4*w^2+4*b^2+(F-b^2)^2 ≤ d*w^2 := by
    dsimp [F,b,a]
    linarith only [P.1]
  have B : d*w^2 ≤ 4*w^2+(E*w)^2 := by
    linarith only [mul_le_mul_of_nonneg_right c (sq_nonneg w)]
  have C : F ≤ 2 := by
    linarith only [A,B,sq_nonneg (F-b^2-2),
      mul_nonneg (sub_nonneg.mpr small) (show 0 ≤ 2+E*w by positivity)]
  have H : 4*w^2+F^2 ≤ d*w^2 := by
    linarith only [A,mul_nonneg (sub_nonneg.mpr C) (sq_nonneg b),sq_nonneg (b^2)]
  have vs : d+4*a^2 ≤ V^2 := by
    have tmp := congrArg (fun t : ℝ => t^2) T
    dsimp [a]
    linarith only [tmp,D,sq_nonneg (p+y-(q+x))]
  have hl := Frontier.upper (-F) (E*w) (by positivity) (by linarith only [H,B])
  change -E*w ≤ F ∧ F ≤ E*w ∧ w^2+1+a^2 ≤ V*w
  refine ⟨by linarith only [hl],Frontier.upper _ _ (by positivity) (by linarith only [H,B]),?_⟩
  apply Frontier.upper _ _ (by linarith only [P.2.2,sq_nonneg w])
  dsimp [F] at H
  linarith only [H,mul_le_mul_of_nonneg_right vs (sq_nonneg w)]

theorem arbitrary (E W : ℝ) (he : 0 < E) (es : 52325*E^2 ≤ 464)
    (m : Feasible Three false E W) : optimum E ≤ W := by
  obtain ⟨s,U,Z,hs,small,hz,a,b,c,val⟩ := parameters E he es
  obtain ⟨qa,pa,gap,ll,rr,last,size⟩ := Meter.regime4 s U Z E hs small hz he a b c
  obtain ⟨ra,rb,rc⟩ := Meter.contact4 s U Z E a b c
  obtain ⟨x,y,i,j,u,v,_,samples,t⟩ := m
  obtain ⟨V,l⟩ := samples 1 (Or.inl rfl)
  obtain ⟨M,r⟩ := samples 2 (Or.inr (Or.inl rfl))
  simp only [one_mul] at l
  let z := Real.sqrt (x*y)
  have pos := mul_pos l.1 l.2.1
  have zp : 0 < z := Real.sqrt_pos.2 pos
  have zs : z^2=x*y := Real.sq_sqrt pos.le
  have A := sampleCap zs l
  have B := sampleCap (show (2*z)^2=(2*x)*(2*y) by rw [mul_pow,zs];ring) r
  have C := sampleCap (show (4*z)^2=(4*x)*(4*y) by rw [mul_pow,zs];ring) t
  have tr := (Assembly.diskFromCap _ _ _ _ _ (by positivity) he C).2
  let q := (i+u+(j+v))/2
  let p := (i+2*u+(j+2*v))/2
  let d := (i+4*u+(j+4*v))/2
  obtain ⟨o,hp,ho⟩ : ∃ o : ℝ, 0 ≤ o*p ∧ o^2=1 := by
    rcases le_total 0 p with hp|hp
    · exact ⟨1,by simpa using hp,by norm_num⟩
    · exact ⟨-1,by linarith,by norm_num⟩
  have id (r w : ℝ) : Frontier.F (o*r) w = Frontier.F r w := by
    unfold Frontier.F
    rw [mul_pow,ho,one_mul]
  rw [val,show 8*Z+E=2*((2:ℝ)^2*Z)+E by ring]
  apply Frontier.frontier 2 E z Z (o*q) (o*p) (o*d) (U-s) (2*U-s) (4*U-s) W
      (by norm_num) he zp hp qa pa gap (by dsimp [q,p,d];ring) (by ring) ra rb
      (by norm_num; exact rc) ll (by linarith only [rr]) last
      (by linarith only [size]) (by linarith only [tr])
  intro hc
  have h1 := squeezeCross _ _ _ _ _ zp he A (by linarith only [hc,mul_pos he zp])
  have h2 := squeezeCross _ _ _ _ _ (by positivity) he B (by linarith only [hc,mul_pos he zp])
  have h4 := squeezeCross _ _ _ _ _ (by positivity) he C (by linarith only [hc])
  rw [id q,id p,id d,mul_pow o d,ho,one_mul,show (2:ℝ)^2=4 by norm_num]
  exact ⟨h1.2.1,h2.1,h4.2.1,h4.2.2⟩
end NoiseBounds
