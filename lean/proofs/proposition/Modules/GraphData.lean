import Mathlib
namespace ThreeTransfer
abbrev I := Fin 11
abbrev Z := Matrix I I ℤ
def A : Z := Matrix.of fun i j => ![![0,1,-1,1,1,0,0,-1,-1,0,0],
  ![-1,0,1,-1,-1,1,1,0,0,0,0],
  ![1,-1,0,0,0,-1,-1,1,1,0,0],
  ![-1,1,0,0,0,0,0,0,0,-1,-1],
  ![-1,1,0,0,0,0,0,0,0,1,1],
  ![0,-1,1,0,0,0,0,0,0,-1,0],
  ![0,-1,1,0,0,0,0,0,0,1,0],
  ![1,0,-1,0,0,0,0,0,0,0,0],
  ![1,0,-1,0,0,0,0,0,0,0,0],
  ![0,0,0,1,-1,1,-1,0,0,0,0],
  ![0,0,0,1,-1,0,0,0,0,0,0]] i j

def J : Z := Matrix.of fun i j => ![![1,1,1,0,0,0,0,0,0,0,0],
  ![1,1,1,0,0,0,0,0,0,0,0],
  ![1,1,1,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0]] i j

def U : Z := Matrix.of fun i j => ![![2,-1,-1,0,0,0,0,0,0,0,0],
  ![-1,2,-1,0,0,0,0,0,0,0,0],
  ![-1,-1,2,0,0,0,0,0,0,0,0],
  ![-1,-1,2,0,0,0,0,0,0,0,0],
  ![-1,-1,2,0,0,0,0,0,0,0,0],
  ![2,-1,-1,0,0,0,0,0,0,0,0],
  ![2,-1,-1,0,0,0,0,0,0,0,0],
  ![-1,2,-1,0,0,0,0,0,0,0,0],
  ![-1,2,-1,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0]] i j

def B : Z := Matrix.of fun i j => ![![0,-3,3,0,0,0,0,0,0,0,0],
  ![3,0,-3,0,0,0,0,0,0,0,0],
  ![-3,3,0,0,0,0,0,0,0,0,0],
  ![-3,3,0,0,0,0,0,0,0,0,0],
  ![-3,3,0,0,0,0,0,0,0,0,0],
  ![0,-3,3,0,0,0,0,0,0,0,0],
  ![0,-3,3,0,0,0,0,0,0,0,0],
  ![3,0,-3,0,0,0,0,0,0,0,0],
  ![3,0,-3,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0]] i j

def V : Z := Matrix.of fun i j => ![![4,-2,-2,0,0,0,0,0,0,0,0],
  ![-2,4,-2,0,0,0,0,0,0,0,0],
  ![-2,-2,4,0,0,0,0,0,0,0,0],
  ![1,1,-2,0,0,0,0,0,0,0,0],
  ![1,1,-2,0,0,0,0,0,0,0,0],
  ![-2,1,1,0,0,0,0,0,0,0,0],
  ![-2,1,1,0,0,0,0,0,0,0,0],
  ![1,-2,1,0,0,0,0,0,0,0,0],
  ![1,-2,1,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0]] i j

def D : Z := Matrix.of fun i j => ![![0,12,-12,0,0,0,0,0,0,0,0],
  ![-12,0,12,0,0,0,0,0,0,0,0],
  ![12,-12,0,0,0,0,0,0,0,0,0],
  ![-6,6,0,0,0,0,0,0,0,0,0],
  ![-6,6,0,0,0,0,0,0,0,0,0],
  ![0,-6,6,0,0,0,0,0,0,0,0],
  ![0,-6,6,0,0,0,0,0,0,0,0],
  ![6,0,-6,0,0,0,0,0,0,0,0],
  ![6,0,-6,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0]] i j

def P : Z := Matrix.of fun i j => ![![1,0,0,0,0,0,0,0,0,0,0],
  ![0,1,0,0,0,0,0,0,0,0,0],
  ![0,0,1,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0]] i j

def C : Z := Matrix.of fun i j => ![![0,1,-1,0,0,0,0,0,0,0,0],
  ![-1,0,1,0,0,0,0,0,0,0,0],
  ![1,-1,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0]] i j

def dot (M N : Z) (i j : I) := M i 0 * N 0 j +
  M i 1 * N 1 j +
  M i 2 * N 2 j +
  M i 3 * N 3 j +
  M i 4 * N 4 j +
  M i 5 * N 5 j +
  M i 6 * N 6 j +
  M i 7 * N 7 j +
  M i 8 * N 8 j +
  M i 9 * N 9 j +
  M i 10 * N 10 j
lemma dot_eq (M N : Z) (i j : I) : (M * N) i j = dot M N i j := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, dot]
  norm_num
  ring


def eachPair (p : I → I → Prop) [∀ i j, Decidable (p i j)] : Bool :=
  (List.finRange 11).all fun i => (List.finRange 11).all fun j => decide (p i j)

theorem byPair (p : I → I → Prop) [∀ i j, Decidable (p i j)]
    (h : eachPair p = true) : ∀ i j, p i j := by
  simpa [eachPair,List.all_eq_true] using h

lemma checkZ (p q : I → I → ℤ)
    (h : @eachPair (fun i j => p i j = q i j) (fun _ _ => Int.decEq _ _) = true) :
    ∀ i j, p i j = q i j :=
  @byPair _ (fun _ _ => Int.decEq _ _) h

theorem mulJ : ∀ i j : I, (A * J) i j = 0 := by
  simp_rw [dot_eq]
  exact checkZ (dot A J) (fun _ _ => 0) (by decide +kernel)

theorem mulU : ∀ i j : I, (A * U) i j = B i j := by
  simp_rw [dot_eq]
  exact checkZ (dot A U) (fun i j => B i j) (by decide +kernel)

theorem mulB : ∀ i j : I, (A * B) i j = -3 * U i j := by
  simp_rw [dot_eq]
  exact checkZ (dot A B) (fun i j => -3 * U i j) (by decide +kernel)

theorem mulV : ∀ i j : I, (A * V) i j = D i j := by
  simp_rw [dot_eq]
  exact checkZ (dot A V) (fun i j => D i j) (by decide +kernel)

theorem mulD : ∀ i j : I, (A * D) i j = -12 * V i j := by
  simp_rw [dot_eq]
  exact checkZ (dot A D) (fun i j => -12 * V i j) (by decide +kernel)

theorem splitP : ∀ i j : I, 9 * P i j = 3 * J i j + U i j + V i j :=
  checkZ (fun i j => 9 * P i j) (fun i j => 3 * J i j + U i j + V i j) (by decide +kernel)
theorem skew : ∀ i j : I, A j i = - A i j :=
  checkZ (fun i j => A j i) (fun i j => -A i j) (by decide +kernel)
theorem entries : ∀ i j : I, A i j = 0 ∨ A i j = 1 ∨ A i j = -1 :=
  @byPair (fun i j => A i j = 0 ∨ A i j = 1 ∨ A i j = -1)
    (fun _ _ => by infer_instance) (by decide +kernel)

def sum11 (f : I → ℤ) := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10
lemma sum_eq (f : I → ℤ) : (∑ i, f i) = sum11 f := by
  simp only [Fin.sum_univ_succ,sum11]
  norm_num
  ring

def score (x : I) : ℤ := sum11 fun y => (A x y)^2 * sum11 fun z => (A y z)^2

theorem score0 : score 0 = 24 := by decide +kernel
theorem score1 : score 1 = 26 := by decide +kernel
theorem score2 : score 2 = 22 := by decide +kernel
end ThreeTransfer
