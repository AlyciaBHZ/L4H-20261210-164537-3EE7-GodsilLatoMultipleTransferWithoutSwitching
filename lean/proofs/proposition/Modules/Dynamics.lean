import Target
import GraphData
import Rotation

open scoped Matrix.Norms.Operator
open NormedSpace Real
namespace ThreeTransfer
noncomputable section
def liftZ (M : Z) : Mat 11 := M.map (fun x => (x : ℝ))

lemma lm (M N : Z) (i j : I) :
    (liftZ M * liftZ N) i j = ((M * N) i j : ℝ) := by
  unfold liftZ
  rw [← Matrix.map_mul_intCast]
  rfl

lemma oriented : GodsilLato.IsOrientedAdjacency (liftZ A) := by
  unfold GodsilLato.IsOrientedAdjacency liftZ
  simp only [Matrix.map_apply]
  refine ⟨fun a => ?_, fun a b => ?_, fun a b => ?_⟩
  · have h := skew a a
    exact_mod_cast (show A a a = 0 by omega)
  · exact_mod_cast skew a b
  · rcases entries a b with h|h|h <;> simp [h]

lemma no_switch {a b : I} (hne : score a ≠ score b) :
    ¬ GodsilLato.Switches (liftZ A) a b := by
  rintro ⟨σ,s,rfl,hs,he⟩
  have same (x y : I) : A (σ x) (σ y) ^ 2 = A x y ^ 2 := by
    have h := congrArg (fun r : ℝ => r^2) (he x y)
    have sq (i : I) : s i ^ 2 = 1 := by rcases hs i with h|h <;> norm_num [h]
    simp only [liftZ,Matrix.map_apply,mul_pow,sq,one_mul] at h
    exact_mod_cast h
  apply hne
  unfold score
  simp_rw [← sum_eq]
  refine Fintype.sum_equiv σ _ _ fun y => ?_
  rw [same]
  congr 1
  exact Fintype.sum_equiv σ _ _ fun z => (same y z).symm

lemma equation (t : ℝ) :
    (9:ℝ) • (exp (t • liftZ A) * liftZ P) =
      (3:ℝ) • liftZ J +
      (cos (t*√3) • liftZ U + (sin (t*√3) / √3) • liftZ B) +
      (cos (t*(2*√3)) • liftZ V + (sin (t*(2*√3)) / (2*√3)) • liftZ D) := by
  have hj : liftZ A * liftZ J = 0 := by
    ext i j
    rw [lm,mulJ]; simp
  have hu : liftZ A * liftZ U = liftZ B := by
    ext i j
    rw [lm,mulU]; rfl
  have hv : liftZ A * liftZ V = liftZ D := by
    ext i j
    rw [lm,mulV]; rfl
  have hb : liftZ A * liftZ B = (-(√3 ^ 2)) • liftZ U := by
    ext i j
    rw [lm,mulB,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    simp [liftZ]
  have hd : liftZ A * liftZ D = (-((2*√3) ^ 2)) • liftZ V := by
    ext i j
    rw [lm,mulD,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num [liftZ]
  have split : (9:ℝ) • liftZ P = (3:ℝ) • liftZ J + liftZ U + liftZ V := by
    ext i j
    simp only [liftZ, Matrix.map_apply, Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    exact_mod_cast splitP i j
  rw [← mul_smul_comm,split,mul_add,mul_add,mul_smul_comm,steady _ _ hj,
    rotate _ _ _ (√3) (by positivity) hu hb,rotate _ _ _ (2*√3) (by positivity) hv hd]
end
end ThreeTransfer
