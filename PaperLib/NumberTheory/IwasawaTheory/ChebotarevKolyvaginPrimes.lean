module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Mazur–Rubin Kolyvagin Primes, Chebotarev Involution Selection, and Local Tate Duality

Self-contained formalization of Mazur–Rubin Kolyvagin prime selection, eigen-decomposition of
complex-conjugation involutions over `ZMod (p ^ k)` (`p` odd, `k ≥ 1`), finite-singular local
Tate duality, global reciprocity bounds on modified Selmer modules over squarefree Kolyvagin
moduli, and compiled sharpness counterexamples at `p = 2` and at trivial Frobenius `Frob = 1`.
-/

@[expose] public section

namespace NumberTheory.IwasawaTheory.ChebotarevKolyvagin

/-! ### Section 1. Involution Eigen-Decomposition and Kolyvagin Operators over `ZMod (p ^ k)` -/

/-- Componentwise extensionality on `Fin 2 → α`. -/
lemma finTwo_ext {α : Type*} {u v : Fin 2 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
/-- Entrywise extensionality on `2 × 2` matrices `Matrix (Fin 2) (Fin 2) α`. -/
lemma matTwo_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α} (h00 : A 0 0 = B 0 0)
    (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B :=
  finTwo_ext (finTwo_ext h00 h01) (finTwo_ext h10 h11)
/-- Coprimality `Nat.Coprime 2 (p ^ k)` for any odd prime `p` and exponent `k`. -/
theorem coprime_two_odd_prime_pow {p : ℕ} [hp : Fact p.Prime] (hodd : p ≠ 2) (k : ℕ) :
    Nat.Coprime 2 (p ^ k) := by
  refine (?_ : Nat.Coprime 2 p).pow_right k
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  exact fun hdvd => hodd ((hp.out.eq_one_or_self_of_dvd 2 hdvd).resolve_left (by decide)).symm
/-- For any odd prime `p` and exponent `k`, `2` is a unit in `ZMod (p ^ k)`. -/
theorem isUnit_two_zmod_pow {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) (k : ℕ) :
    IsUnit (2 : ZMod (p ^ k)) :=
  (ZMod.isUnit_iff_coprime 2 (p ^ k)).mpr (coprime_two_odd_prime_pow hodd k)
/-- For any odd prime `p` and exponent `k`, `-2` is a unit in `ZMod (p ^ k)`. -/
theorem isUnit_neg_two_zmod_pow {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) (k : ℕ) :
    IsUnit (-2 : ZMod (p ^ k)) := (isUnit_two_zmod_pow hodd k).neg
/-- Diagonal complex-conjugation involution matrix `diag(1, -1)` in `M_2(R)`. -/
def kolyvaginDiagMatrix (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![1, 0], ![0, -1]]
/-- Non-diagonal unipotently sheared involution matrix `[[1, -2], [0, -1]]` in `M_2(R)`. -/
def kolyvaginShearedMatrix (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![1, -2], ![0, -1]]
/-- Elementary upper-triangular transvection `[[1, 1], [0, 1]]` in `GL_2(R)`. -/
def unipotentShearGL2 (R : Type*) [CommRing R] : Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.of ![![1, 1], ![0, 1]]
  inv := Matrix.of ![![1, -1], ![0, 1]]
  val_inv := matTwo_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two]) (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two])
  inv_val := matTwo_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two]) (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two])
/-- Involutive relation `diag(1, -1) ^ 2 = 1` in `M_2(R)`. -/
theorem kolyvaginDiagMatrix_sq (R : Type*) [CommRing R] :
    kolyvaginDiagMatrix R * kolyvaginDiagMatrix R = 1 :=
  matTwo_ext (by simp [kolyvaginDiagMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [kolyvaginDiagMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [kolyvaginDiagMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [kolyvaginDiagMatrix, Matrix.mul_apply, Fin.sum_univ_two])
/-- Characteristic polynomial `(X - 1)(X + 1) = X ^ 2 - 1` of `kolyvaginDiagMatrix`. -/
theorem kolyvaginDiagMatrix_charpoly (R : Type*) [CommRing R] [Nontrivial R] :
    (kolyvaginDiagMatrix R).charpoly = (Polynomial.X - 1) * (Polynomial.X + 1) ∧
      (kolyvaginDiagMatrix R).charpoly = Polynomial.X ^ 2 - 1 := by
  have htr : (kolyvaginDiagMatrix R).trace = 0 := by simp [kolyvaginDiagMatrix, Matrix.trace]
  have hdet : (kolyvaginDiagMatrix R).det = -1 := by simp [kolyvaginDiagMatrix, Matrix.det_fin_two]
  have hcp : (kolyvaginDiagMatrix R).charpoly = Polynomial.X ^ 2 - 1 := by
    rw [Matrix.charpoly_fin_two, htr, hdet]
    simp [sub_eq_add_neg]
  exact ⟨hcp.trans (by ring), hcp⟩
/-- Conjugacy identity `U * diag(1, -1) * U⁻¹ = kolyvaginShearedMatrix` in `M_2(R)`. -/
theorem kolyvaginShearedMatrix_eq_conj (R : Type*) [CommRing R] :
    (unipotentShearGL2 R).val * kolyvaginDiagMatrix R * (unipotentShearGL2 R).inv =
      kolyvaginShearedMatrix R := matTwo_ext
    (by simp [unipotentShearGL2, kolyvaginDiagMatrix, kolyvaginShearedMatrix, Matrix.mul_apply,
          Fin.sum_univ_two])
    (by
      simp [unipotentShearGL2, kolyvaginDiagMatrix, kolyvaginShearedMatrix, Matrix.mul_apply,
        Fin.sum_univ_two]
      ring)
    (by simp [unipotentShearGL2, kolyvaginDiagMatrix, kolyvaginShearedMatrix, Matrix.mul_apply,
          Fin.sum_univ_two])
    (by simp [unipotentShearGL2, kolyvaginDiagMatrix, kolyvaginShearedMatrix, Matrix.mul_apply,
          Fin.sum_univ_two])
/-- Involutive relation `kolyvaginShearedMatrix ^ 2 = 1` in `M_2(R)`. -/
theorem kolyvaginShearedMatrix_sq (R : Type*) [CommRing R] :
    kolyvaginShearedMatrix R * kolyvaginShearedMatrix R = 1 :=
  matTwo_ext (by simp [kolyvaginShearedMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [kolyvaginShearedMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [kolyvaginShearedMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [kolyvaginShearedMatrix, Matrix.mul_apply, Fin.sum_univ_two])
/-- Characteristic polynomial `(X - 1)(X + 1) = X ^ 2 - 1` of `kolyvaginShearedMatrix`. -/
theorem kolyvaginShearedMatrix_charpoly (R : Type*) [CommRing R] [Nontrivial R] :
    (kolyvaginShearedMatrix R).charpoly = (Polynomial.X - 1) * (Polynomial.X + 1) ∧
      (kolyvaginShearedMatrix R).charpoly = Polynomial.X ^ 2 - 1 := by
  have htr : (kolyvaginShearedMatrix R).trace = 0 := by simp [kolyvaginShearedMatrix, Matrix.trace]
  have hdet : (kolyvaginShearedMatrix R).det = -1 := by
    simp [kolyvaginShearedMatrix, Matrix.det_fin_two]
  have hcp : (kolyvaginShearedMatrix R).charpoly = Polynomial.X ^ 2 - 1 := by
    rw [Matrix.charpoly_fin_two, htr, hdet]
    simp [sub_eq_add_neg]
  exact ⟨hcp.trans (by ring), hcp⟩
/-- Rank-`2` free `R`-module equipped with a complex-conjugation involution `τ` and a
`(+1, -1)`-eigenbasis `(plusGen, minusGen)` (Mazur–Rubin Chapter 3 hypothesis `(H.2)`). -/
structure KolyvaginInvolutionEndomorphism (R : Type*) [CommRing R]
    (T : Type*) [AddCommGroup T] [Module R T] where
  /-- The involution endomorphism `τ : T →ₗ[R] T`. -/
  involution : T →ₗ[R] T
  /-- Involutive identity `τ ∘ₗ τ = id`. -/
  involution_sq : involution.comp involution = LinearMap.id
  /-- Plus-eigenvector `e_+` with eigenvalue `+1`. -/
  plusGen : T
  /-- Minus-eigenvector `e_-` with eigenvalue `-1`. -/
  minusGen : T
  /-- Eigenvalue `+1` relation `τ(e_+) = e_+`. -/
  involution_plusGen : involution plusGen = plusGen
  /-- Eigenvalue `-1` relation `τ(e_-) = -e_-`. -/
  involution_minusGen : involution minusGen = -minusGen
  /-- Free rank-`2` coordinate isomorphism `(a, b) ↦ a • e_+ + b • e_-`. -/
  coordEquiv : (R × R) ≃ₗ[R] T
  /-- Explicit coordinate formula in terms of `(plusGen, minusGen)`. -/
  coordEquiv_apply : ∀ a b : R, coordEquiv (a, b) = a • plusGen + b • minusGen
/-- Diagonal ground producer of `KolyvaginInvolutionEndomorphism` on `Fin 2 → R`. -/
def diagonalInvolutionEndomorphism (R : Type*) [CommRing R] :
    KolyvaginInvolutionEndomorphism R (Fin 2 → R) where
  involution := Matrix.mulVecLin (kolyvaginDiagMatrix R)
  involution_sq := by rw [← Matrix.mulVecLin_mul, kolyvaginDiagMatrix_sq, Matrix.mulVecLin_one]
  plusGen := ![1, 0]
  minusGen := ![0, 1]
  involution_plusGen := finTwo_ext
    (by simp [kolyvaginDiagMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    (by simp [kolyvaginDiagMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  involution_minusGen := finTwo_ext
    (by simp [kolyvaginDiagMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    (by simp [kolyvaginDiagMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  coordEquiv := {
    toFun := fun ab => ![ab.1, ab.2]
    map_add' := fun _ _ => finTwo_ext rfl rfl
    map_smul' := fun _ _ => finTwo_ext rfl rfl
    invFun := fun v => (v 0, v 1)
    left_inv := fun _ => by simp
    right_inv := fun _ => finTwo_ext rfl rfl }
  coordEquiv_apply := fun _ _ => finTwo_ext (by simp) (by simp)
/-- Sheared non-diagonal ground producer of `KolyvaginInvolutionEndomorphism` on `Fin 2 → R`. -/
def shearedInvolutionEndomorphism (R : Type*) [CommRing R] :
    KolyvaginInvolutionEndomorphism R (Fin 2 → R) where
  involution := Matrix.mulVecLin (kolyvaginShearedMatrix R)
  involution_sq := by rw [← Matrix.mulVecLin_mul, kolyvaginShearedMatrix_sq, Matrix.mulVecLin_one]
  plusGen := ![1, 0]
  minusGen := ![1, 1]
  involution_plusGen := finTwo_ext
    (by simp [kolyvaginShearedMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    (by simp [kolyvaginShearedMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  involution_minusGen := finTwo_ext
    (by
      simp [kolyvaginShearedMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring)
    (by simp [kolyvaginShearedMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  coordEquiv := {
    toFun := fun ab => ![ab.1 + ab.2, ab.2]
    map_add' := fun x y => finTwo_ext (add_add_add_comm x.1 x.2 y.1 y.2).symm rfl
    map_smul' := fun r x => finTwo_ext (mul_add r x.1 x.2).symm rfl
    invFun := fun v => (v 0 - v 1, v 1)
    left_inv := fun _ => by simp
    right_inv := fun _ => finTwo_ext (by simp) rfl }
  coordEquiv_apply := fun _ _ => finTwo_ext (by simp) (by simp)
/-- Transport of a `KolyvaginInvolutionEndomorphism` along an `R`-linear isomorphism `g`. -/
def conjInvolutionEndomorphism {R : Type*} [CommRing R] {T T' : Type*}
    [AddCommGroup T] [Module R T] [AddCommGroup T'] [Module R T']
    (E : KolyvaginInvolutionEndomorphism R T) (g : T ≃ₗ[R] T') :
    KolyvaginInvolutionEndomorphism R T' where
  involution := g.toLinearMap.comp (E.involution.comp g.symm.toLinearMap)
  involution_sq := by
    ext x
    have hsq := LinearMap.congr_fun E.involution_sq (g.symm x)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hsq
    simp [hsq]
  plusGen := g E.plusGen
  minusGen := g E.minusGen
  involution_plusGen := by simp [E.involution_plusGen]
  involution_minusGen := by simp [E.involution_minusGen]
  coordEquiv := E.coordEquiv.trans g
  coordEquiv_apply := fun a b => by simp [E.coordEquiv_apply, map_add, map_smul]

namespace KolyvaginInvolutionEndomorphism

section GeneralRing

variable {R : Type*} [CommRing R] {T : Type*} [AddCommGroup T] [Module R T]
  (E : KolyvaginInvolutionEndomorphism R T)
/-- Shifted Frobenius-minus-one operator `τ - id : T →ₗ[R] T`. -/
def frobSubOne : T →ₗ[R] T := E.involution - LinearMap.id
/-- Divided-characteristic-polynomial operator `τ + id : T →ₗ[R] T`. -/
def frobPlusOne : T →ₗ[R] T := E.involution + LinearMap.id
/-- Action of `τ` in `(e_+, e_-)` coordinates: `(a, b) ↦ (a, -b)`. -/
@[scoped simp] theorem involution_coordEquiv (a b : R) :
    E.involution (E.coordEquiv (a, b)) = E.coordEquiv (a, -b) := by
  rw [E.coordEquiv_apply, E.coordEquiv_apply, map_add, map_smul, map_smul,
    E.involution_plusGen, E.involution_minusGen, smul_neg, neg_smul]
/-- Action of `τ - id` in `(e_+, e_-)` coordinates: `(a, b) ↦ (0, -2 * b)`. -/
theorem frobSubOne_coordEquiv (a b : R) :
    E.frobSubOne (E.coordEquiv (a, b)) = E.coordEquiv (0, (-2 : R) * b) := by
  have hsub : E.frobSubOne (E.coordEquiv (a, b)) =
      E.involution (E.coordEquiv (a, b)) - E.coordEquiv (a, b) := rfl
  have h2b : -b - b = (-2 : R) * b := by ring
  rw [hsub, E.involution_coordEquiv, ← map_sub]
  exact congrArg E.coordEquiv (Prod.ext (sub_self a) h2b)
/-- Action of `τ + id` in `(e_+, e_-)` coordinates: `(a, b) ↦ (2 * a, 0)`. -/
theorem frobPlusOne_coordEquiv (a b : R) :
    E.frobPlusOne (E.coordEquiv (a, b)) = E.coordEquiv ((2 : R) * a, 0) := by
  have hadd : E.frobPlusOne (E.coordEquiv (a, b)) =
      E.involution (E.coordEquiv (a, b)) + E.coordEquiv (a, b) := rfl
  rw [hadd, E.involution_coordEquiv, ← map_add]
  exact congrArg E.coordEquiv (Prod.ext (two_mul a).symm (neg_add_cancel b))
/-- Composite annihilation `(τ - id) ∘ₗ (τ + id) = 0`. -/
theorem frobSubOne_comp_frobPlusOne : E.frobSubOne.comp E.frobPlusOne = 0 := by
  ext x
  have hsq := LinearMap.congr_fun E.involution_sq x
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hsq
  simp only [frobSubOne, frobPlusOne, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.id_apply, map_add, hsq, LinearMap.zero_apply]
  abel
/-- Composite annihilation `(τ + id) ∘ₗ (τ - id) = 0`. -/
theorem frobPlusOne_comp_frobSubOne : E.frobPlusOne.comp E.frobSubOne = 0 := by
  ext x
  have hsq := LinearMap.congr_fun E.involution_sq x
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hsq
  simp only [frobSubOne, frobPlusOne, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.id_apply, map_sub, hsq, LinearMap.zero_apply]
  abel

end GeneralRing

section OddPrimePower

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {T : Type*} [AddCommGroup T] [Module (ZMod (p ^ k)) T]
  (E : KolyvaginInvolutionEndomorphism (ZMod (p ^ k)) T)
/-- Mazur–Rubin kernel identification: for odd `p`, `ker(τ - 1)` is spanned by `e_+`. -/
theorem ker_frobSubOne_eq_span_plusGen (hodd : p ≠ 2) :
    LinearMap.ker E.frobSubOne = Submodule.span (ZMod (p ^ k)) {E.plusGen} := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  refine ⟨fun hx => ?_, fun ⟨a, ha⟩ => ?_⟩
  · let ab := E.coordEquiv.symm x
    have hxab : E.coordEquiv (ab.1, ab.2) = x := E.coordEquiv.apply_symm_apply x
    rw [← hxab, E.frobSubOne_coordEquiv] at hx
    have hzero := E.coordEquiv.injective (hx.trans (map_zero E.coordEquiv).symm)
    have hb : ab.2 = 0 :=
      (isUnit_neg_two_zmod_pow hodd k).mul_right_eq_zero.mp (congrArg Prod.snd hzero)
    exact ⟨ab.1, by rw [← hxab, hb, E.coordEquiv_apply, zero_smul, add_zero]⟩
  · have ha0 : a • E.plusGen = E.coordEquiv (a, 0) := by
      rw [E.coordEquiv_apply, zero_smul, add_zero]
    rw [← ha, ha0, E.frobSubOne_coordEquiv, mul_zero]
    exact map_zero E.coordEquiv
/-- Rank-`1` free `ZMod (p ^ k)`-isomorphism `ZMod (p ^ k) ≃ₗ ker(τ - 1)` sending `1 ↦ e_+`. -/
noncomputable def kerFrobSubOneEquiv (hodd : p ≠ 2) :
    ZMod (p ^ k) ≃ₗ[ZMod (p ^ k)] LinearMap.ker E.frobSubOne where
  toFun a := ⟨a • E.plusGen, by
    rw [E.ker_frobSubOne_eq_span_plusGen hodd]
    exact Submodule.mem_span_singleton.mpr ⟨a, rfl⟩⟩
  map_add' a₁ a₂ := Subtype.ext (add_smul a₁ a₂ E.plusGen)
  map_smul' r a := Subtype.ext (mul_smul r a E.plusGen)
  invFun x := (E.coordEquiv.symm x.1).1
  left_inv a := by
    dsimp only
    have ha : a • E.plusGen = E.coordEquiv (a, 0) := by
      rw [E.coordEquiv_apply, zero_smul, add_zero]
    rw [ha, E.coordEquiv.symm_apply_apply]
  right_inv x := by
    ext
    dsimp only
    have hx : x.1 ∈ Submodule.span (ZMod (p ^ k)) {E.plusGen} := by
      rw [← E.ker_frobSubOne_eq_span_plusGen hodd]
      exact x.2
    rcases Submodule.mem_span_singleton.mp hx with ⟨a, ha⟩
    have hcoord : E.coordEquiv (a, 0) = x.1 := by rw [E.coordEquiv_apply, zero_smul, add_zero, ha]
    have h1 : (E.coordEquiv.symm x.1).1 = a := by rw [← hcoord, E.coordEquiv.symm_apply_apply]
    rw [h1, ha]
/-- For odd `p`, `range(τ - 1)` is spanned by `e_-` since `-2` is invertible in `ZMod (p ^ k)`. -/
theorem range_frobSubOne_eq_span_minusGen (hodd : p ≠ 2) :
    LinearMap.range E.frobSubOne = Submodule.span (ZMod (p ^ k)) {E.minusGen} := by
  ext y
  rw [LinearMap.mem_range, Submodule.mem_span_singleton]
  refine ⟨fun ⟨x, hx⟩ => ⟨(-2 : ZMod (p ^ k)) * (E.coordEquiv.symm x).2, ?_⟩, fun ⟨c, hc⟩ => ?_⟩
  · have hxab : E.frobSubOne x =
        E.coordEquiv (0, (-2 : ZMod (p ^ k)) * (E.coordEquiv.symm x).2) := by
      conv_lhs => rw [← E.coordEquiv.apply_symm_apply x]
      exact E.frobSubOne_coordEquiv _ _
    rw [← hx, hxab, E.coordEquiv_apply, zero_smul, zero_add]
  · let hu := isUnit_neg_two_zmod_pow hodd k
    refine ⟨E.coordEquiv (0, ((hu.unit⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) * c), ?_⟩
    rw [← hc, E.frobSubOne_coordEquiv, ← mul_assoc, IsUnit.mul_val_inv hu, one_mul,
      E.coordEquiv_apply, zero_smul, zero_add]
/-- Mazur–Rubin Lemma 3.5.3 cyclic quotient isomorphism `(T ⧸ range(τ - 1)) ≃ₗ ZMod (p ^ k)`. -/
noncomputable def cokerFrobSubOneEquiv (hodd : p ≠ 2) :
    (T ⧸ LinearMap.range E.frobSubOne) ≃ₗ[ZMod (p ^ k)] ZMod (p ^ k) :=
  let projFst : T →ₗ[ZMod (p ^ k)] ZMod (p ^ k) :=
    (LinearMap.fst (ZMod (p ^ k)) (ZMod (p ^ k)) (ZMod (p ^ k))).comp E.coordEquiv.symm.toLinearMap
  have hker : LinearMap.range E.frobSubOne ≤ LinearMap.ker projFst := fun y hy => by
    rcases Submodule.mem_span_singleton.mp ((E.range_frobSubOne_eq_span_minusGen hodd) ▸ hy) with
      ⟨b, rfl⟩
    have hb : b • E.minusGen = E.coordEquiv (0, b) := by
      rw [E.coordEquiv_apply, zero_smul, zero_add]
    exact LinearMap.mem_ker.mpr (by simp [projFst, hb])
  { toLinearMap := Submodule.liftQ (LinearMap.range E.frobSubOne) projFst hker
    invFun := fun a => Submodule.Quotient.mk (a • E.plusGen)
    left_inv := fun q => by
      rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
      change Submodule.Quotient.mk ((projFst x) • E.plusGen) = Submodule.Quotient.mk x
      rw [Submodule.Quotient.eq]
      let ab := E.coordEquiv.symm x
      change ab.1 • E.plusGen - x ∈ LinearMap.range E.frobSubOne
      rw [← E.coordEquiv.apply_symm_apply x, E.coordEquiv_apply, sub_add_eq_sub_sub, sub_self,
        zero_sub, ← neg_smul, E.range_frobSubOne_eq_span_minusGen hodd]
      exact Submodule.mem_span_singleton.mpr ⟨-ab.2, rfl⟩
    right_inv := fun a => by
      change projFst (a • E.plusGen) = a
      have ha : a • E.plusGen = E.coordEquiv (a, 0) := by
        rw [E.coordEquiv_apply, zero_smul, add_zero]
      simp [projFst, ha] }
/-- Exact cardinalities `|ker(τ - 1)| = p ^ k` and `|T ⧸ range(τ - 1)| = p ^ k` for odd `p`. -/
theorem card_ker_and_coker_frobSubOne [Fintype T]
    [DecidablePred fun x : T => x ∈ LinearMap.ker E.frobSubOne]
    [Fintype (T ⧸ LinearMap.range E.frobSubOne)] (hodd : p ≠ 2) :
    Fintype.card (LinearMap.ker E.frobSubOne) = p ^ k ∧
      Fintype.card (T ⧸ LinearMap.range E.frobSubOne) = p ^ k := by
  have hp0 : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  exact ⟨(Fintype.card_congr (E.kerFrobSubOneEquiv hodd).toEquiv.symm).trans (ZMod.card (p ^ k)),
    (Fintype.card_congr (E.cokerFrobSubOneEquiv hodd).toEquiv).trans (ZMod.card (p ^ k))⟩
/-- Cyclicity of `T ⧸ range(τ - 1)` as a `1`-generated `ZMod (p ^ k)`-module spanned by `[e_+]`. -/
theorem coker_frobSubOne_span_singleton (hodd : p ≠ 2) :
    Submodule.span (ZMod (p ^ k)) {Submodule.Quotient.mk E.plusGen} =
      (⊤ : Submodule (ZMod (p ^ k)) (T ⧸ LinearMap.range E.frobSubOne)) :=
  eq_top_iff.mpr fun q _ => Submodule.mem_span_singleton.mpr
    ⟨E.cokerFrobSubOneEquiv hodd q, (E.cokerFrobSubOneEquiv hodd).symm_apply_apply q⟩
/-- Direct-sum complementarity `IsCompl (ker(τ - 1)) (range(τ - 1))` over `ZMod (p ^ k)`. -/
theorem isCompl_ker_range_frobSubOne (hodd : p ≠ 2) :
    IsCompl (LinearMap.ker E.frobSubOne) (LinearMap.range E.frobSubOne) := by
  refine isCompl_iff.mpr ⟨disjoint_iff.mpr ?_, codisjoint_iff_le_sup.mpr fun x _ => ?_⟩
  · ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hxk, hxr⟩ => ?_, fun h => h.symm ▸ ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩
    rcases Submodule.mem_span_singleton.mp ((E.ker_frobSubOne_eq_span_plusGen hodd) ▸ hxk) with
      ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp ((E.range_frobSubOne_eq_span_minusGen hodd) ▸ hxr) with
      ⟨b, hb⟩
    have hcoord : E.coordEquiv (a, -b) = 0 := by
      rw [E.coordEquiv_apply, neg_smul, hb, add_neg_cancel]
    have ha : a = 0 :=
      congrArg Prod.fst (E.coordEquiv.injective (hcoord.trans (map_zero E.coordEquiv).symm))
    rw [ha, zero_smul]
  · let ab := E.coordEquiv.symm x
    have hx : ab.1 • E.plusGen + ab.2 • E.minusGen = x :=
      (E.coordEquiv_apply ab.1 ab.2).symm.trans (E.coordEquiv.apply_symm_apply x)
    exact hx ▸ Submodule.add_mem_sup
      ((E.ker_frobSubOne_eq_span_plusGen hodd).symm ▸ Submodule.mem_span_singleton.mpr ⟨ab.1, rfl⟩)
      ((E.range_frobSubOne_eq_span_minusGen hodd).symm ▸
        Submodule.mem_span_singleton.mpr ⟨ab.2, rfl⟩)

end OddPrimePower

end KolyvaginInvolutionEndomorphism

/-- Kolyvagin norm (trace) operator `N_m(σ) = ∑_{i=0}^{m-1} σ ^ i`. -/
def kolyvaginNormOp {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (m : ℕ) (σ : M →ₗ[R] M) : M →ₗ[R] M := ∑ i ∈ Finset.range m, σ ^ i
/-- Kolyvagin derivative operator `D_m(σ) = ∑_{i=0}^{m-1} (m - 1 - i) • σ ^ i`. -/
def kolyvaginDerivOp {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (m : ℕ) (σ : M →ₗ[R] M) : M →ₗ[R] M := ∑ i ∈ Finset.range m, ((m - 1 - i : ℕ) : R) • (σ ^ i)
/-- Exact Kolyvagin telescoping identity `(σ - id) ∘ₗ D_m(σ) = N_m(σ) - m • id`. -/
theorem frobSubOne_comp_kolyvaginDerivOp {R : Type*} [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M] (m : ℕ) (σ : M →ₗ[R] M) :
    (σ - LinearMap.id).comp (kolyvaginDerivOp m σ) =
      kolyvaginNormOp m σ - (m : R) • LinearMap.id := by
  induction m with
  | zero => simp [kolyvaginDerivOp, kolyvaginNormOp]
  | succ m ih =>
    have hnorm : kolyvaginNormOp (m + 1) σ = LinearMap.id + σ.comp (kolyvaginNormOp m σ) := by
      ext x
      simp only [kolyvaginNormOp, Finset.sum_range_succ', LinearMap.add_apply, LinearMap.id_apply,
        LinearMap.comp_apply, LinearMap.sum_apply, map_sum, pow_zero]
      rw [add_comm]
      refine congrArg (x + ·) (Finset.sum_congr rfl fun i _ => ?_)
      rw [pow_succ']
      rfl
    have hderiv : kolyvaginDerivOp (m + 1) σ =
        (m : R) • LinearMap.id + σ.comp (kolyvaginDerivOp m σ) := by
      ext x
      simp only [kolyvaginDerivOp, Finset.sum_range_succ', LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.id_apply, LinearMap.comp_apply, LinearMap.sum_apply,
        map_sum, pow_zero, Nat.add_sub_cancel, Nat.sub_zero, map_smul]
      rw [add_comm]
      refine congrArg ((m : R) • x + ·) (Finset.sum_congr rfl fun i hi => ?_)
      have him : i < m := Finset.mem_range.mp hi
      have hsub : m - (i + 1) = m - 1 - i := by omega
      rw [hsub, pow_succ']
      rfl
    have hcomm : (σ - LinearMap.id).comp σ = σ.comp (σ - LinearMap.id) := LinearMap.ext fun _ =>
      by simp
    rw [hderiv, LinearMap.comp_add, LinearMap.comp_smul, LinearMap.comp_id, ← LinearMap.comp_assoc,
      hcomm, LinearMap.comp_assoc, ih, LinearMap.comp_sub, LinearMap.comp_smul, LinearMap.comp_id,
      hnorm]
    ext x
    simp [add_smul, sub_eq_add_neg]
    abel
/-- Over `ZMod (p ^ k)`, at cyclic order `m = p ^ k`, `(σ - id) ∘ₗ D_{p ^ k}(σ) = N_{p ^ k}(σ)`. -/
theorem zmodPow_kolyvagin_telescoping {p k : ℕ} {M : Type*}
    [AddCommGroup M] [Module (ZMod (p ^ k)) M] (σ : M →ₗ[ZMod (p ^ k)] M) :
    (σ - LinearMap.id).comp (kolyvaginDerivOp (p ^ k) σ) = kolyvaginNormOp (p ^ k) σ := by
  rw [frobSubOne_comp_kolyvaginDerivOp, ZMod.natCast_self (p ^ k), zero_smul, sub_zero]
/-- Any norm-annihilated Euler class `x ∈ ker(N_{p ^ k}(σ))` has derivative in `ker(σ - id)`. -/
theorem kolyvaginDerivOp_mem_ker_of_mem_ker_norm {p k : ℕ} {M : Type*}
    [AddCommGroup M] [Module (ZMod (p ^ k)) M] (σ : M →ₗ[ZMod (p ^ k)] M) {x : M}
    (hx : x ∈ LinearMap.ker (kolyvaginNormOp (p ^ k) σ)) :
    kolyvaginDerivOp (p ^ k) σ x ∈ LinearMap.ker (σ - LinearMap.id) := by
  rw [LinearMap.mem_ker] at hx ⊢
  simpa only [LinearMap.comp_apply, hx] using
    LinearMap.congr_fun (zmodPow_kolyvagin_telescoping σ) x

/-! ### Section 2. Conjugacy Invariance and Chebotarev Selection of Admissible Primes -/

/-- Conjugacy-class invariance (Mazur–Rubin §3.5) of rank-`1` Frobenius kernel and quotient. -/
theorem conjClasses_kolyvagin_quotient_equiv {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    (hodd : p ≠ 2) {k : ℕ} {T : Type*} [AddCommGroup T] [Module (ZMod (p ^ k)) T]
    (ρ : G →* (T ≃ₗ[ZMod (p ^ k)] T)) {τ σ : G}
    (E : KolyvaginInvolutionEndomorphism (ZMod (p ^ k)) T) (hτ : (ρ τ).toLinearMap = E.involution)
    (hconj : ConjClasses.mk σ = ConjClasses.mk τ) :
    Nonempty (LinearMap.ker ((ρ σ).toLinearMap - LinearMap.id) ≃ₗ[ZMod (p ^ k)] ZMod (p ^ k)) ∧
      Nonempty ((T ⧸ LinearMap.range ((ρ σ).toLinearMap - LinearMap.id))
        ≃ₗ[ZMod (p ^ k)] ZMod (p ^ k)) := by
  rcases isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hconj.symm) with ⟨c, rfl⟩
  let Eσ := conjInvolutionEndomorphism E (ρ c)
  have hfrob : Eσ.frobSubOne = (ρ (c * τ * c⁻¹)).toLinearMap - LinearMap.id := LinearMap.ext
    fun x => by simp [KolyvaginInvolutionEndomorphism.frobSubOne, Eσ, conjInvolutionEndomorphism,
      map_mul, map_inv, ← hτ]
  exact hfrob ▸ ⟨⟨(Eσ.kerFrobSubOneEquiv hodd).symm⟩, ⟨Eσ.cokerFrobSubOneEquiv hodd⟩⟩
/-- Unique nontrivial quadratic character `χ_4 : (ZMod 4)ˣ →* ℤˣ` sending `1 ↦ 1` and `3 ↦ -1`. -/
def chiFourSign : (ZMod 4)ˣ →* ℤˣ where
  toFun u := if (u : ZMod 4) = 1 then 1 else -1
  map_one' := by decide
  map_mul' := by decide
/-- Arithmetic realization of a Galois involution conjugacy class at conductor `M` with cyclotomic
projection to `ZMod (p ^ k)`. -/
structure FrobeniusInvolutionRealization (p k : ℕ)
    (T : Type*) [AddCommGroup T] [Module (ZMod (p ^ k)) T] where
  /-- Arithmetic conductor `M ≥ 1` outside which Frobenius elements are defined. -/
  conductor : ℕ
  /-- Nonvanishing `conductor ≠ 0`. -/
  conductor_ne_zero : conductor ≠ 0
  /-- Target involution module structure `τ` on `T`. -/
  targetInvolution : KolyvaginInvolutionEndomorphism (ZMod (p ^ k)) T
  /-- Group homomorphism assigning `GL(T)` automorphisms to units modulo `conductor`. -/
  frobRep : (ZMod conductor)ˣ →* (T ≃ₗ[ZMod (p ^ k)] T)
  /-- Distinguished residue unit `u ∈ (ZMod conductor)ˣ` realizing a conjugate of `τ`. -/
  targetResidue : (ZMod conductor)ˣ
  /-- Conjugating `ZMod (p ^ k)`-automorphism `g` on `T`. -/
  conjEquiv : T ≃ₗ[ZMod (p ^ k)] T
  /-- Realization identity `frobRep(targetResidue) = g ∘ τ ∘ g⁻¹`. -/
  frobRep_targetResidue :
    (frobRep targetResidue).toLinearMap =
      conjEquiv.toLinearMap.comp (targetInvolution.involution.comp conjEquiv.symm.toLinearMap)
  /-- Cyclotomic conductor divisibility `p ^ k ∣ conductor`. -/
  pow_dvd_conductor : p ^ k ∣ conductor
  /-- Cyclotomic triviality `targetResidue ≡ 1 (mod p ^ k)`. -/
  targetResidue_cast_eq_one :
    ZMod.castHom pow_dvd_conductor (ZMod (p ^ k)) (targetResidue : ZMod conductor) = 1
/-- Coprimality `Nat.Coprime 4 (p ^ k)` for any odd prime `p` and exponent `k`. -/
theorem crtCoprimeFour {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) (k : ℕ) : Nat.Coprime 4 (p ^ k) := by
  have h2 : Nat.Coprime 2 p := by simpa only [pow_one] using coprime_two_odd_prime_pow hodd 1
  exact (h2.mul_left h2).pow_right k
/-- Chinese-remainder unit in `(ZMod (4 * p ^ k))ˣ` reducing to `-1 (mod 4)` and `1 (mod p ^ k)`. -/
def crtTargetUnit (p : ℕ) [Fact p.Prime] (hodd : p ≠ 2) (k : ℕ) : (ZMod (4 * p ^ k))ˣ :=
  Units.map (ZMod.chineseRemainder (crtCoprimeFour hodd k)).symm.toRingHom.toMonoidHom
    (MulEquiv.prodUnits.symm (-1, 1))
/-- Reduction of `crtTargetUnit` modulo `4` equals `-1` (`3 mod 4`). -/
theorem crtTargetUnit_mod_four {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) (k : ℕ) :
    ZMod.unitsMap (dvd_mul_right 4 (p ^ k)) (crtTargetUnit p hodd k) = -1 := by
  ext
  let cr := ZMod.chineseRemainder (crtCoprimeFour hodd k)
  have hfst : ZMod.castHom (dvd_mul_right 4 (p ^ k)) (ZMod 4) =
      (RingHom.fst (ZMod 4) (ZMod (p ^ k))).comp cr.toRingHom := Subsingleton.elim _ _
  exact (DFunLike.congr_fun hfst (cr.symm (-1, 1))).trans (congrArg Prod.fst
    (cr.apply_symm_apply (-1, 1)))
/-- Reduction of `crtTargetUnit` modulo `p ^ k` equals `1`. -/
theorem crtTargetUnit_mod_pow {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) (k : ℕ) :
    ZMod.castHom (dvd_mul_left (p ^ k) 4) (ZMod (p ^ k))
      (crtTargetUnit p hodd k : ZMod (4 * p ^ k)) = 1 := by
  let cr := ZMod.chineseRemainder (crtCoprimeFour hodd k)
  have hsnd : ZMod.castHom (dvd_mul_left (p ^ k) 4) (ZMod (p ^ k)) =
      (RingHom.snd (ZMod 4) (ZMod (p ^ k))).comp cr.toRingHom := Subsingleton.elim _ _
  exact (DFunLike.congr_fun hsnd (cr.symm (-1, 1))).trans (congrArg Prod.snd
    (cr.apply_symm_apply (-1, 1)))
/-- Involutive action `((ε : ℤ) : R) * (((ε : ℤ) : R) * x) = x` for any sign `ε ∈ ℤˣ`. -/
lemma intUnits_sq_mul {R : Type*} [CommRing R] (ε : ℤˣ) (x : R) :
    ((ε : ℤ) : R) * (((ε : ℤ) : R) * x) = x := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · simp
/-- Group homomorphism `ℤˣ →* ((Fin 2 → R) ≃ₗ[R] (Fin 2 → R))` acting via `diag(1, ε)`. -/
def diagSignRep (R : Type*) [CommRing R] : ℤˣ →* ((Fin 2 → R) ≃ₗ[R] (Fin 2 → R)) where
  toFun ε := {
    toFun := fun v => ![v 0, ((ε : ℤ) : R) * v 1]
    map_add' := fun x y => finTwo_ext rfl (mul_add ((ε : ℤ) : R) (x 1) (y 1))
    map_smul' := fun r x => finTwo_ext rfl (mul_left_comm ((ε : ℤ) : R) r (x 1))
    invFun := fun v => ![v 0, ((ε : ℤ) : R) * v 1]
    left_inv := fun v => finTwo_ext rfl (intUnits_sq_mul ε (v 1))
    right_inv := fun v => finTwo_ext rfl (intUnits_sq_mul ε (v 1)) }
  map_one' := LinearEquiv.ext fun _ => finTwo_ext rfl (by simp)
  map_mul' _ _ := LinearEquiv.ext fun _ => finTwo_ext rfl (by simp [mul_assoc])
/-- Linear automorphism of `Fin 2 → R` induced by `unipotentShearGL2 R`. -/
def shearLinearEquiv (R : Type*) [CommRing R] : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R) where
  toFun := Matrix.mulVecLin (unipotentShearGL2 R).val
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := Matrix.mulVecLin (unipotentShearGL2 R).inv
  left_inv v := by
    change (Matrix.mulVecLin (unipotentShearGL2 R).inv).comp
      (Matrix.mulVecLin (unipotentShearGL2 R).val) v = v
    rw [← Matrix.mulVecLin_mul, (unipotentShearGL2 R).inv_val, Matrix.mulVecLin_one]
    rfl
  right_inv v := by
    change (Matrix.mulVecLin (unipotentShearGL2 R).val).comp
      (Matrix.mulVecLin (unipotentShearGL2 R).inv) v = v
    rw [← Matrix.mulVecLin_mul, (unipotentShearGL2 R).val_inv, Matrix.mulVecLin_one]
    rfl
/-- Diagonal realization at conductor `4 * p ^ k` for any odd prime `p` and level `k`. -/
def diagFrobeniusRealization (p : ℕ) [Fact p.Prime] (hodd : p ≠ 2) (k : ℕ) :
    FrobeniusInvolutionRealization p k (Fin 2 → ZMod (p ^ k)) where
  conductor := 4 * p ^ k
  conductor_ne_zero := mul_ne_zero (by decide) (pow_ne_zero k (Fact.out : p.Prime).ne_zero)
  targetInvolution := diagonalInvolutionEndomorphism (ZMod (p ^ k))
  frobRep := (diagSignRep (ZMod (p ^ k))).comp
    (chiFourSign.comp (ZMod.unitsMap (dvd_mul_right 4 (p ^ k))))
  targetResidue := crtTargetUnit p hodd k
  conjEquiv := LinearEquiv.refl (ZMod (p ^ k)) (Fin 2 → ZMod (p ^ k))
  frobRep_targetResidue := by
    have hm4 := crtTargetUnit_mod_four hodd k
    have hchi : chiFourSign (-1) = -1 := by decide
    refine LinearMap.ext fun _ => ?_
    simp only [MonoidHom.comp_apply, hm4, hchi]
    exact finTwo_ext (by simp [diagSignRep, diagonalInvolutionEndomorphism, kolyvaginDiagMatrix,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two])
      (by simp [diagSignRep, diagonalInvolutionEndomorphism, kolyvaginDiagMatrix, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two])
  pow_dvd_conductor := dvd_mul_left (p ^ k) 4
  targetResidue_cast_eq_one := crtTargetUnit_mod_pow hodd k
/-- Ground producer 1 (`p = 3`, arbitrary `k`): diagonal realization at conductor `4 * 3 ^ k`. -/
def modThreeDiagFrobeniusRealization (k : ℕ) :
    FrobeniusInvolutionRealization 3 k (Fin 2 → ZMod (3 ^ k)) :=
  @diagFrobeniusRealization 3 ⟨Nat.prime_three⟩ (by decide) k
/-- Ground producer 2 (general odd prime `p`, arbitrary `k`): sheared `GL_2(ZMod (p ^ k))`
realization at conductor `4 * p ^ k` conjugated by `shearLinearEquiv`. -/
def oddPrimeShearedFrobeniusRealization (p : ℕ) [Fact p.Prime] (hodd : p ≠ 2) (k : ℕ) :
    FrobeniusInvolutionRealization p k (Fin 2 → ZMod (p ^ k)) where
  conductor := 4 * p ^ k
  conductor_ne_zero := mul_ne_zero (by decide) (pow_ne_zero k (Fact.out : p.Prime).ne_zero)
  targetInvolution := diagonalInvolutionEndomorphism (ZMod (p ^ k))
  frobRep := (MulAut.conj (shearLinearEquiv (ZMod (p ^ k)))).toMonoidHom.comp
    (diagFrobeniusRealization p hodd k).frobRep
  targetResidue := crtTargetUnit p hodd k
  conjEquiv := shearLinearEquiv (ZMod (p ^ k))
  frobRep_targetResidue := LinearMap.ext fun v =>
    congrArg (shearLinearEquiv (ZMod (p ^ k)))
      (LinearMap.congr_fun (diagFrobeniusRealization p hodd k).frobRep_targetResidue
        ((shearLinearEquiv (ZMod (p ^ k))).symm v))
  pow_dvd_conductor := dvd_mul_left (p ^ k) 4
  targetResidue_cast_eq_one := crtTargetUnit_mod_pow hodd k
/-- Mazur–Rubin admissibility predicate for a Kolyvagin prime `ℓ` away from a finite bad set `S`. -/
def IsAdmissibleKolyvaginPrime {p k : ℕ} {T : Type*} [AddCommGroup T] [Module (ZMod (p ^ k)) T]
    (ℱ : FrobeniusInvolutionRealization p k T) (S : Finset ℕ) (ℓ : ℕ) : Prop :=
  ℓ.Prime ∧ ℓ ∉ S ∧ ∃ hcop : ℓ.Coprime ℱ.conductor, (ℓ : ZMod (p ^ k)) = 1 ∧
    ∃ g : T ≃ₗ[ZMod (p ^ k)] T, (ℱ.frobRep (ZMod.unitOfCoprime ℓ hcop)).toLinearMap =
      g.toLinearMap.comp (ℱ.targetInvolution.involution.comp g.symm.toLinearMap)
/-- Finite set of pairwise distinct admissible Kolyvagin primes outside `S`. -/
def IsKolyvaginPrimeFinset {p k : ℕ} {T : Type*} [AddCommGroup T] [Module (ZMod (p ^ k)) T]
    (ℱ : FrobeniusInvolutionRealization p k T) (S L : Finset ℕ) : Prop :=
  ∀ ℓ ∈ L, IsAdmissibleKolyvaginPrime ℱ S ℓ
private lemma isAdmissible_of_eq_targetResidue {p k : ℕ} {T : Type*}
    [AddCommGroup T] [Module (ZMod (p ^ k)) T]
    (ℱ : FrobeniusInvolutionRealization p k T) (S : Finset ℕ) (ℓ : ℕ) (hprime : ℓ.Prime)
    (hnotmem : ℓ ∉ S) (heq : (ℓ : ZMod ℱ.conductor) = (ℱ.targetResidue : ZMod ℱ.conductor)) :
    IsAdmissibleKolyvaginPrime ℱ S ℓ := by
  have hcop : ℓ.Coprime ℱ.conductor :=
    (ZMod.isUnit_iff_coprime ℓ ℱ.conductor).mp (heq.symm ▸ ℱ.targetResidue.isUnit)
  have hcast : (ℓ : ZMod (p ^ k)) = 1 := by
    have hc := congrArg (ZMod.castHom ℱ.pow_dvd_conductor (ZMod (p ^ k))) heq
    rw [ZMod.castHom_apply, ZMod.cast_natCast ℱ.pow_dvd_conductor] at hc
    exact hc.trans ℱ.targetResidue_cast_eq_one
  refine ⟨hprime, hnotmem, hcop, hcast, ℱ.conjEquiv, ?_⟩
  have hunit : ZMod.unitOfCoprime ℓ hcop = ℱ.targetResidue := Units.ext heq
  rw [hunit]
  exact ℱ.frobRep_targetResidue
private lemma modThree_natCast_eq_target (k ℓ : ℕ)
    (h4 : (ℓ : ZMod 4) = -1) (h3k : (ℓ : ZMod (3 ^ k)) = 1) :
    (ℓ : ZMod (modThreeDiagFrobeniusRealization k).conductor) =
      ((modThreeDiagFrobeniusRealization k).targetResidue :
        ZMod (modThreeDiagFrobeniusRealization k).conductor) := by
  let cr := ZMod.chineseRemainder (@crtCoprimeFour 3 ⟨Nat.prime_three⟩ (by decide) k)
  exact cr.injective ((map_natCast cr ℓ).trans
    ((Prod.ext h4 h3k).trans (cr.apply_symm_apply (-1, 1)).symm))
/-- Numerical ground producer 1 for `IsAdmissibleKolyvaginPrime`: `ℓ = 7` at `(3, 1)`. -/
theorem isAdmissibleKolyvaginPrime_seven_modThree :
    IsAdmissibleKolyvaginPrime (modThreeDiagFrobeniusRealization 1) {2, 3} 7 :=
  isAdmissible_of_eq_targetResidue _ {2, 3} 7 (by decide) (by decide)
    (modThree_natCast_eq_target 1 7 (by decide) (by decide))
/-- Numerical ground producer 2 for `IsAdmissibleKolyvaginPrime`: `ℓ = 19` at `(3, 2)`. -/
theorem isAdmissibleKolyvaginPrime_nineteen_modThreeSq :
    IsAdmissibleKolyvaginPrime (modThreeDiagFrobeniusRealization 2) {2, 3, 7} 19 :=
  isAdmissible_of_eq_targetResidue _ {2, 3, 7} 19 (by decide) (by decide)
    (modThree_natCast_eq_target 2 19 (by decide) (by decide))
/-- Numerical ground producer 1 for `IsKolyvaginPrimeFinset`: `{7, 19}` at `(3, 1)`. -/
theorem isKolyvaginPrimeFinset_seven_nineteen_modThree :
    IsKolyvaginPrimeFinset (modThreeDiagFrobeniusRealization 1) {2, 3} {7, 19} := fun _ hℓ =>
  (Finset.mem_insert.mp hℓ).elim (fun h => h ▸ isAdmissibleKolyvaginPrime_seven_modThree)
    (fun h => Finset.mem_singleton.mp h ▸
      isAdmissible_of_eq_targetResidue _ {2, 3} 19 (by decide) (by decide)
        (modThree_natCast_eq_target 1 19 (by decide) (by decide)))
/-- Numerical ground producer 2 for `IsKolyvaginPrimeFinset`: `{19}` at `(3, 2)`. -/
theorem isKolyvaginPrimeFinset_singleton_nineteen_modThreeSq :
    IsKolyvaginPrimeFinset (modThreeDiagFrobeniusRealization 2) {2, 3, 7} {19} := fun _ hℓ =>
  Finset.mem_singleton.mp hℓ ▸ isAdmissibleKolyvaginPrime_nineteen_modThreeSq
/-- Arithmetic Chebotarev–Dirichlet prime selection: for every `FrobeniusInvolutionRealization`,
bad set `S`, and bound `N`, there exists an admissible Kolyvagin prime `ℓ > N`. -/
theorem exists_admissibleKolyvaginPrime_gt {p k : ℕ} {T : Type*}
    [AddCommGroup T] [Module (ZMod (p ^ k)) T]
    (ℱ : FrobeniusInvolutionRealization p k T) (S : Finset ℕ) (N : ℕ) :
    ∃ ℓ > N, IsAdmissibleKolyvaginPrime ℱ S ℓ := by
  have hc0 : NeZero ℱ.conductor := ⟨ℱ.conductor_ne_zero⟩
  rcases Nat.forall_exists_prime_gt_and_eq_mod ℱ.targetResidue.isUnit (max N (S.sup id)) with
    ⟨ℓ, hℓB, hprime, heq⟩
  have hnotmem : ℓ ∉ S := fun hmem =>
    lt_irrefl ℓ (lt_of_le_of_lt (Finset.le_sup (f := id) hmem)
      (lt_of_le_of_lt (le_max_right N (S.sup id)) hℓB))
  exact ⟨ℓ, lt_of_le_of_lt (le_max_left N (S.sup id)) hℓB,
    isAdmissible_of_eq_targetResidue ℱ S ℓ hprime hnotmem heq⟩
/-- Infinitude of admissible Kolyvagin primes away from any finite bad set `S`. -/
theorem infinite_setOf_isAdmissibleKolyvaginPrime {p k : ℕ} {T : Type*}
    [AddCommGroup T] [Module (ZMod (p ^ k)) T]
    (ℱ : FrobeniusInvolutionRealization p k T) (S : Finset ℕ) :
    {ℓ : ℕ | IsAdmissibleKolyvaginPrime ℱ S ℓ}.Infinite := Set.infinite_iff_exists_gt.mpr fun n =>
    let ⟨ℓ, hgt, hadm⟩ := exists_admissibleKolyvaginPrime_gt ℱ S n
    ⟨ℓ, hadm, hgt⟩
/-- Exact prime-power cyclotomic divisibility `p ^ k ∣ ℓ - 1` at any admissible Kolyvagin prime. -/
theorem admissibleKolyvaginPrime_pow_dvd_sub_one {p k : ℕ} {T : Type*}
    [AddCommGroup T] [Module (ZMod (p ^ k)) T]
    {ℱ : FrobeniusInvolutionRealization p k T} {S : Finset ℕ} {ℓ : ℕ}
    (hℓ : IsAdmissibleKolyvaginPrime ℱ S ℓ) : p ^ k ∣ ℓ - 1 := by
  rcases hℓ with ⟨hprime, _, _, hcast, _⟩
  refine (ZMod.natCast_eq_zero_iff (ℓ - 1) (p ^ k)).mp ?_
  rw [Nat.cast_sub hprime.one_lt.le, hcast, Nat.cast_one, sub_self]
/-- Mazur–Rubin Lemma 3.5.3 at any admissible Kolyvagin prime `ℓ`: both `ker(Frob_ℓ - 1)` and
`T ⧸ range(Frob_ℓ - 1)` are free of rank `1` over `ZMod (p ^ k)`. -/
theorem admissibleKolyvaginPrime_ker_and_coker_equiv {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2)
    {k : ℕ} {T : Type*} [AddCommGroup T] [Module (ZMod (p ^ k)) T]
    {ℱ : FrobeniusInvolutionRealization p k T} {S : Finset ℕ} {ℓ : ℕ}
    (hℓ : IsAdmissibleKolyvaginPrime ℱ S ℓ) : ∃ hcop : ℓ.Coprime ℱ.conductor,
      Nonempty (LinearMap.ker ((ℱ.frobRep (ZMod.unitOfCoprime ℓ hcop)).toLinearMap - LinearMap.id)
        ≃ₗ[ZMod (p ^ k)] ZMod (p ^ k)) ∧ Nonempty ((T ⧸ LinearMap.range
        ((ℱ.frobRep (ZMod.unitOfCoprime ℓ hcop)).toLinearMap - LinearMap.id))
        ≃ₗ[ZMod (p ^ k)] ZMod (p ^ k)) := by
  rcases hℓ with ⟨_, _, hcop, _, g, hg⟩
  let Eℓ := conjInvolutionEndomorphism ℱ.targetInvolution g
  have hfrob : Eℓ.frobSubOne =
      (ℱ.frobRep (ZMod.unitOfCoprime ℓ hcop)).toLinearMap - LinearMap.id := by
    simp [KolyvaginInvolutionEndomorphism.frobSubOne, Eℓ, conjInvolutionEndomorphism, hg]
  exact ⟨hcop, hfrob ▸ ⟨⟨(Eℓ.kerFrobSubOneEquiv hodd).symm⟩, ⟨Eℓ.cokerFrobSubOneEquiv hodd⟩⟩⟩
/-- Existence of arbitrary-cardinality finite sets of pairwise distinct admissible primes. -/
theorem exists_kolyvaginPrimeFinset_card {p k : ℕ} {T : Type*}
    [AddCommGroup T] [Module (ZMod (p ^ k)) T]
    (ℱ : FrobeniusInvolutionRealization p k T) (S : Finset ℕ) (r : ℕ) :
    ∃ L : Finset ℕ, L.card = r ∧ IsKolyvaginPrimeFinset ℱ S L := by
  induction r with
  | zero => exact ⟨∅, rfl, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  | succ r ih =>
    rcases ih with ⟨L, hcard, hL⟩
    rcases exists_admissibleKolyvaginPrime_gt ℱ (S ∪ L) 0 with ⟨ℓ, _, hadm⟩
    have hnotS : ℓ ∉ S := fun hs => hadm.2.1 (Finset.mem_union_left L hs)
    have hnotL : ℓ ∉ L := fun hl => hadm.2.1 (Finset.mem_union_right S hl)
    refine ⟨insert ℓ L, by rw [Finset.card_insert_of_notMem hnotL, hcard], fun q hq => ?_⟩
    exact (Finset.mem_insert.mp hq).elim (fun h => h ▸ ⟨hadm.1, hnotS, hadm.2.2⟩) (hL q)
/-- Every `IsKolyvaginPrimeFinset` produces a squarefree modulus `∏ ℓ ∈ L, ℓ` coprime to `M`. -/
theorem squarefree_and_coprime_prod_of_isKolyvaginPrimeFinset {p k : ℕ} {T : Type*}
    [AddCommGroup T] [Module (ZMod (p ^ k)) T]
    {ℱ : FrobeniusInvolutionRealization p k T} {S L : Finset ℕ}
    (hL : IsKolyvaginPrimeFinset ℱ S L) :
    Squarefree (∏ ℓ ∈ L, ℓ) ∧ Nat.Coprime (∏ ℓ ∈ L, ℓ) ℱ.conductor :=
  ⟨Finset.squarefree_prod_of_pairwise_isCoprime (fun q₁ hq₁ q₂ hq₂ hne =>
        Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hL q₁ hq₁).1 (hL q₂ hq₂).1).mpr hne))
      (fun q hq => (hL q hq).1.squarefree),
    Nat.coprime_prod_left_iff.mpr fun ℓ hℓ => (hL ℓ hℓ).2.2.choose⟩
/-! ### Section 3. Finite-Singular Local Cohomology and Lagrangian Local Tate Duality -/

/-- Local tame Galois cohomology module `H^1(K_ℓ, T) = (T ⧸ (τ - 1)T) × ker(τ - 1)`. -/
abbrev LocalKolyvaginCohomology {R : Type*} [CommRing R] {T : Type*}
    [AddCommGroup T] [Module R T] (E : KolyvaginInvolutionEndomorphism R T) : Type _ :=
  (T ⧸ LinearMap.range E.frobSubOne) × LinearMap.ker E.frobSubOne
/-- Unramified (finite) local cohomology submodule `H^1_f = {(x_f, 0)}`. -/
def finiteLocalSubmodule {R : Type*} [CommRing R] {T : Type*} [AddCommGroup T] [Module R T]
    (E : KolyvaginInvolutionEndomorphism R T) : Submodule R (LocalKolyvaginCohomology E) :=
  LinearMap.ker (LinearMap.snd R (T ⧸ LinearMap.range E.frobSubOne) (LinearMap.ker E.frobSubOne))
/-- Totally tamely ramified (transverse) local cohomology submodule `H^1_tr = {(0, x_s)}`. -/
def transverseLocalSubmodule {R : Type*} [CommRing R] {T : Type*} [AddCommGroup T] [Module R T]
    (E : KolyvaginInvolutionEndomorphism R T) : Submodule R (LocalKolyvaginCohomology E) :=
  LinearMap.ker (LinearMap.fst R (T ⧸ LinearMap.range E.frobSubOne) (LinearMap.ker E.frobSubOne))
/-- Singular restriction projection `∂_ℓ : H^1(K_ℓ, T) →ₗ[R] H^1_s(K_ℓ, T) = ker(τ - 1)`. -/
def singularProj {R : Type*} [CommRing R] {T : Type*} [AddCommGroup T] [Module R T]
    (E : KolyvaginInvolutionEndomorphism R T) :
    LocalKolyvaginCohomology E →ₗ[R] LinearMap.ker E.frobSubOne :=
  LinearMap.snd R (T ⧸ LinearMap.range E.frobSubOne) (LinearMap.ker E.frobSubOne)
/-- Transverse splitting `H^1 = H^1_f ⊕ H^1_tr` (`IsCompl` of submodules). -/
theorem isCompl_finite_transverse {R : Type*} [CommRing R] {T : Type*}
    [AddCommGroup T] [Module R T] (E : KolyvaginInvolutionEndomorphism R T) :
    IsCompl (finiteLocalSubmodule E) (transverseLocalSubmodule E) := by
  refine isCompl_iff.mpr ⟨disjoint_iff.mpr ?_, codisjoint_iff_le_sup.mpr fun x _ => ?_⟩
  · ext x
    simp only [Submodule.mem_inf, finiteLocalSubmodule, transverseLocalSubmodule,
      LinearMap.mem_ker, LinearMap.snd_apply, LinearMap.fst_apply, Submodule.mem_bot]
    exact ⟨fun ⟨h2, h1⟩ => Prod.ext h1 h2, fun h => h.symm ▸ ⟨rfl, rfl⟩⟩
  · have hx : (x.1, (0 : LinearMap.ker E.frobSubOne)) + (0, x.2) = x :=
      Prod.ext (add_zero x.1) (zero_add x.2)
    exact hx ▸ Submodule.add_mem_sup rfl rfl
/-- Canonical isomorphism `H^1_tr ≃ₗ[R] H^1_s` induced by `singularProj`. -/
def transverseToSingularEquiv {R : Type*} [CommRing R] {T : Type*}
    [AddCommGroup T] [Module R T] (E : KolyvaginInvolutionEndomorphism R T) :
    transverseLocalSubmodule E ≃ₗ[R] LinearMap.ker E.frobSubOne where
  toFun x := x.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨(0, y), rfl⟩
  left_inv x := Subtype.ext (Prod.ext x.2.symm rfl)
  right_inv _ := rfl
/-- Mazur–Rubin finite-singular comparison homomorphism `φ_ℓ^fs` induced by `R_ℓ(τ) = τ + 1`. -/
noncomputable def finiteSingularMap {R : Type*} [CommRing R] {T : Type*}
    [AddCommGroup T] [Module R T] (E : KolyvaginInvolutionEndomorphism R T) :
    (T ⧸ LinearMap.range E.frobSubOne) →ₗ[R] LinearMap.ker E.frobSubOne :=
  let toKer : T →ₗ[R] LinearMap.ker E.frobSubOne := {
    toFun := fun x => ⟨E.frobPlusOne x,
      LinearMap.mem_ker.mpr (LinearMap.congr_fun E.frobSubOne_comp_frobPlusOne x)⟩
    map_add' := fun x y => Subtype.ext (map_add E.frobPlusOne x y)
    map_smul' := fun r x => Subtype.ext (map_smul E.frobPlusOne r x) }
  Submodule.liftQ (LinearMap.range E.frobSubOne) toKer fun _ ⟨x, hx⟩ =>
    hx ▸ LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.congr_fun E.frobPlusOne_comp_frobSubOne x))
/-- Evaluation `φ_ℓ^fs([e_+]) = 2 • e_+` in `ker(τ - 1)`. -/
theorem finiteSingularMap_mk_plusGen {R : Type*} [CommRing R] {T : Type*}
    [AddCommGroup T] [Module R T] (E : KolyvaginInvolutionEndomorphism R T) :
    (finiteSingularMap E (Submodule.Quotient.mk E.plusGen)).1 = (2 : R) • E.plusGen := by
  dsimp only [finiteSingularMap]
  rw [Submodule.liftQ_apply]
  simp [KolyvaginInvolutionEndomorphism.frobPlusOne, E.involution_plusGen, two_smul]
/-- Mazur–Rubin Lemma 1.2.4 / 3.5.3 isomorphism `φ_ℓ^fs` over `ZMod (p ^ k)` for odd `p`. -/
noncomputable def finiteSingularEquiv {p : ℕ} [Fact p.Prime] {k : ℕ} {T : Type*}
    [AddCommGroup T] [Module (ZMod (p ^ k)) T]
    (E : KolyvaginInvolutionEndomorphism (ZMod (p ^ k)) T) (hodd : p ≠ 2) :
    (T ⧸ LinearMap.range E.frobSubOne) ≃ₗ[ZMod (p ^ k)] LinearMap.ker E.frobSubOne :=
  let hu2 := isUnit_two_zmod_pow hodd k
  { toLinearMap := finiteSingularMap E
    invFun := fun y => Submodule.Quotient.mk
      ((((hu2.unit⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) * (E.kerFrobSubOneEquiv hodd).symm y) •
        E.plusGen)
    left_inv := fun q => by
      change Submodule.Quotient.mk
        ((((hu2.unit⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) *
          (E.kerFrobSubOneEquiv hodd).symm (finiteSingularMap E q)) • E.plusGen) = q
      let a := E.cokerFrobSubOneEquiv hodd q
      have hq : a • Submodule.Quotient.mk E.plusGen = q :=
        (E.cokerFrobSubOneEquiv hodd).symm_apply_apply q
      have hfs : finiteSingularMap E q = E.kerFrobSubOneEquiv hodd ((2 : ZMod (p ^ k)) * a) := by
        rw [← hq, map_smul]
        ext
        change a • (finiteSingularMap E (Submodule.Quotient.mk E.plusGen)).1 =
          ((2 : ZMod (p ^ k)) * a) • E.plusGen
        rw [finiteSingularMap_mk_plusGen, smul_smul, mul_comm]
      rw [hfs, LinearEquiv.symm_apply_apply, ← mul_assoc, IsUnit.val_inv_mul hu2, one_mul,
        Submodule.Quotient.mk_smul, hq]
    right_inv := fun y => by
      ext
      let c : ZMod (p ^ k) :=
        ((hu2.unit⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) * (E.kerFrobSubOneEquiv hodd).symm y
      change (finiteSingularMap E (Submodule.Quotient.mk (c • E.plusGen))).1 = y.1
      rw [Submodule.Quotient.mk_smul, map_smul]
      change c • (finiteSingularMap E (Submodule.Quotient.mk E.plusGen)).1 = y.1
      have hy : ((E.kerFrobSubOneEquiv hodd).symm y) • E.plusGen = y.1 :=
        congrArg Subtype.val ((E.kerFrobSubOneEquiv hodd).apply_symm_apply y)
      have hmul : c * 2 = (E.kerFrobSubOneEquiv hodd).symm y := by
        rw [mul_comm c (2 : ZMod (p ^ k)), ← mul_assoc, IsUnit.mul_val_inv hu2, one_mul]
      rw [finiteSingularMap_mk_plusGen, smul_smul, hmul, hy] }
/-- Induced finite-to-transverse local isomorphism `H^1_f ≃ₗ[ZMod (p ^ k)] H^1_tr`. -/
noncomputable def finiteToTransverseEquiv {p : ℕ} [Fact p.Prime] {k : ℕ} {T : Type*}
    [AddCommGroup T] [Module (ZMod (p ^ k)) T]
    (E : KolyvaginInvolutionEndomorphism (ZMod (p ^ k)) T) (hodd : p ≠ 2) :
    finiteLocalSubmodule E ≃ₗ[ZMod (p ^ k)] transverseLocalSubmodule E :=
  let fstEquiv : finiteLocalSubmodule E ≃ₗ[ZMod (p ^ k)] (T ⧸ LinearMap.range E.frobSubOne) := {
    toFun := fun x => x.1.1
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun q => ⟨(q, 0), rfl⟩
    left_inv := fun x => Subtype.ext (Prod.ext rfl x.2.symm)
    right_inv := fun _ => rfl }
  fstEquiv.trans ((finiteSingularEquiv E hodd).trans (transverseToSingularEquiv E).symm)
/-- Lagrangian local Tate duality splitting `H = H_f ⊕ H_tr` with an alternating `R`-bilinear
pairing under which both `H_f` and `H_tr` equal their own orthogonal complements. -/
structure LocalTateDualitySplitting (R : Type*) [CommRing R]
    (H : Type*) [AddCommGroup H] [Module R H] where
  /-- Unramified (finite) local submodule `H_f ⊆ H`. -/
  finiteSub : Submodule R H
  /-- Transverse local submodule `H_tr ⊆ H`. -/
  transverseSub : Submodule R H
  /-- Direct-sum transverse splitting `H = H_f ⊕ H_tr`. -/
  isCompl_sub : IsCompl finiteSub transverseSub
  /-- Alternating local Tate bilinear pairing `⟨·, ·⟩ : H →ₗ[R] H →ₗ[R] R`. -/
  pairing : H →ₗ[R] H →ₗ[R] R
  /-- Alternating law `⟨x, x⟩ = 0`. -/
  pairing_self : ∀ x : H, pairing x x = 0
  /-- Exact self-orthogonality (Lagrangian property) of `H_f`. -/
  mem_finiteSub_iff_orthog : ∀ x : H, x ∈ finiteSub ↔ ∀ y ∈ finiteSub, pairing x y = 0
  /-- Exact self-orthogonality (Lagrangian property) of `H_tr`. -/
  mem_transverseSub_iff_orthog :
    ∀ x : H, x ∈ transverseSub ↔ ∀ y ∈ transverseSub, pairing x y = 0
/-- Canonical alternating local Tate pairing on `LocalKolyvaginCohomology E` over `ZMod (p ^ k)`. -/
noncomputable def kolyvaginLocalTatePairing {p : ℕ} [Fact p.Prime] {k : ℕ} {T : Type*}
    [AddCommGroup T] [Module (ZMod (p ^ k)) T]
    (E : KolyvaginInvolutionEndomorphism (ZMod (p ^ k)) T) (hodd : p ≠ 2) :
    LocalKolyvaginCohomology E →ₗ[ZMod (p ^ k)]
      LocalKolyvaginCohomology E →ₗ[ZMod (p ^ k)] ZMod (p ^ k) :=
  let cf := (E.cokerFrobSubOneEquiv hodd).toLinearMap.comp
    (LinearMap.fst (ZMod (p ^ k)) (T ⧸ LinearMap.range E.frobSubOne) (LinearMap.ker E.frobSubOne))
  let cs := (E.kerFrobSubOneEquiv hodd).symm.toLinearMap.comp
    (LinearMap.snd (ZMod (p ^ k)) (T ⧸ LinearMap.range E.frobSubOne) (LinearMap.ker E.frobSubOne))
  (LinearMap.mul (ZMod (p ^ k)) (ZMod (p ^ k))).compl₁₂ cf cs -
    (LinearMap.mul (ZMod (p ^ k)) (ZMod (p ^ k))).compl₁₂ cs cf
private lemma kolyvaginLocalTatePairing_apply {p : ℕ} [Fact p.Prime] {k : ℕ} {T : Type*}
    [AddCommGroup T] [Module (ZMod (p ^ k)) T]
    (E : KolyvaginInvolutionEndomorphism (ZMod (p ^ k)) T) (hodd : p ≠ 2)
    (x y : LocalKolyvaginCohomology E) : kolyvaginLocalTatePairing E hodd x y =
      E.cokerFrobSubOneEquiv hodd x.1 * (E.kerFrobSubOneEquiv hodd).symm y.2 -
        (E.kerFrobSubOneEquiv hodd).symm x.2 * E.cokerFrobSubOneEquiv hodd y.1 := rfl
/-- Alternating vanishing `⟨x, x⟩_ℓ = 0` of `kolyvaginLocalTatePairing`. -/
@[scoped simp] theorem kolyvaginLocalTatePairing_self {p : ℕ} [Fact p.Prime] {k : ℕ} {T : Type*}
    [AddCommGroup T] [Module (ZMod (p ^ k)) T]
    (E : KolyvaginInvolutionEndomorphism (ZMod (p ^ k)) T) (hodd : p ≠ 2)
    (x : LocalKolyvaginCohomology E) : kolyvaginLocalTatePairing E hodd x x = 0 := by
  rw [kolyvaginLocalTatePairing_apply]
  ring
/-- Skew-symmetry `⟨x, y⟩_ℓ = -⟨y, x⟩_ℓ` of `kolyvaginLocalTatePairing`. -/
theorem kolyvaginLocalTatePairing_skew {p : ℕ} [Fact p.Prime] {k : ℕ} {T : Type*}
    [AddCommGroup T] [Module (ZMod (p ^ k)) T]
    (E : KolyvaginInvolutionEndomorphism (ZMod (p ^ k)) T) (hodd : p ≠ 2)
    (x y : LocalKolyvaginCohomology E) :
    kolyvaginLocalTatePairing E hodd x y = -kolyvaginLocalTatePairing E hodd y x := by
  rw [kolyvaginLocalTatePairing_apply, kolyvaginLocalTatePairing_apply]
  ring
/-- Nondegeneracy over `ZMod (p ^ k)` at every level `k`: `(∀ y, ⟨x, y⟩_ℓ = 0) ↔ x = 0`. -/
theorem kolyvaginLocalTatePairing_eq_zero_iff {p : ℕ} [Fact p.Prime] {k : ℕ} {T : Type*}
    [AddCommGroup T] [Module (ZMod (p ^ k)) T]
    (E : KolyvaginInvolutionEndomorphism (ZMod (p ^ k)) T) (hodd : p ≠ 2)
    (x : LocalKolyvaginCohomology E) :
    (∀ y, kolyvaginLocalTatePairing E hodd x y = 0) ↔ x = 0 := by
  refine ⟨fun hall => ?_, fun h y => h ▸ by rw [map_zero, LinearMap.zero_apply]⟩
  have h1 := hall (0, E.kerFrobSubOneEquiv hodd 1)
  rw [kolyvaginLocalTatePairing_apply, LinearEquiv.symm_apply_apply, map_zero, mul_one,
    mul_zero, sub_zero] at h1
  have h2 := hall ((E.cokerFrobSubOneEquiv hodd).symm 1, 0)
  rw [kolyvaginLocalTatePairing_apply, LinearEquiv.apply_symm_apply, map_zero, mul_zero,
    mul_one, zero_sub, neg_eq_zero] at h2
  exact Prod.ext
    ((E.cokerFrobSubOneEquiv hodd).injective (h1.trans (map_zero _).symm))
    ((E.kerFrobSubOneEquiv hodd).symm.injective (h2.trans (map_zero _).symm))
/-- Canonical `LocalTateDualitySplitting` on `LocalKolyvaginCohomology E` over `ZMod (p ^ k)`. -/
noncomputable def kolyvaginLocalTateSplitting {p : ℕ} [Fact p.Prime] {k : ℕ} {T : Type*}
    [AddCommGroup T] [Module (ZMod (p ^ k)) T]
    (E : KolyvaginInvolutionEndomorphism (ZMod (p ^ k)) T) (hodd : p ≠ 2) :
    LocalTateDualitySplitting (ZMod (p ^ k)) (LocalKolyvaginCohomology E) where
  finiteSub := finiteLocalSubmodule E
  transverseSub := transverseLocalSubmodule E
  isCompl_sub := isCompl_finite_transverse E
  pairing := kolyvaginLocalTatePairing E hodd
  pairing_self := kolyvaginLocalTatePairing_self E hodd
  mem_finiteSub_iff_orthog := fun x =>
    ⟨fun hx y hy => by
      change x.2 = 0 at hx
      change y.2 = 0 at hy
      rw [kolyvaginLocalTatePairing_apply, hx, hy, map_zero, mul_zero, zero_mul, sub_self],
     fun horth => by
      have h0 := horth ((E.cokerFrobSubOneEquiv hodd).symm 1, 0) rfl
      rw [kolyvaginLocalTatePairing_apply, map_zero, LinearEquiv.apply_symm_apply, mul_zero,
        mul_one, zero_sub, neg_eq_zero] at h0
      exact (E.kerFrobSubOneEquiv hodd).symm.injective (h0.trans (map_zero _).symm)⟩
  mem_transverseSub_iff_orthog := fun x =>
    ⟨fun hx y hy => by
      change x.1 = 0 at hx
      change y.1 = 0 at hy
      rw [kolyvaginLocalTatePairing_apply, hx, hy, map_zero, zero_mul, mul_zero, sub_self],
     fun horth => by
      have h0 := horth (0, E.kerFrobSubOneEquiv hodd 1) rfl
      rw [kolyvaginLocalTatePairing_apply, LinearEquiv.symm_apply_apply, map_zero, mul_one,
        mul_zero, sub_zero] at h0
      exact (E.cokerFrobSubOneEquiv hodd).injective (h0.trans (map_zero _).symm)⟩
/-- Ground producer 1 for `LocalTateDualitySplitting`: `p = 3` at arbitrary level `k`. -/
noncomputable def modThreeLocalTateSplitting (k : ℕ) : LocalTateDualitySplitting (ZMod (3 ^ k))
      (LocalKolyvaginCohomology (diagonalInvolutionEndomorphism (ZMod (3 ^ k)))) :=
  @kolyvaginLocalTateSplitting 3 ⟨Nat.prime_three⟩ k _ _ _
    (diagonalInvolutionEndomorphism (ZMod (3 ^ k))) (by decide)
/-- Ground producer 2 for `LocalTateDualitySplitting`: sheared `GL_2(ZMod (p ^ k))` involution. -/
noncomputable def oddPrimeShearedLocalTateSplitting (p : ℕ) [Fact p.Prime] (hodd : p ≠ 2) (k : ℕ) :
    LocalTateDualitySplitting (ZMod (p ^ k))
      (LocalKolyvaginCohomology (shearedInvolutionEndomorphism (ZMod (p ^ k)))) :=
  kolyvaginLocalTateSplitting (shearedInvolutionEndomorphism (ZMod (p ^ k))) hodd
/-! ### Section 4. Global Reciprocity Law and Modified Selmer Control at Squarefree Moduli -/

/-- Global Poitou–Tate reciprocity configuration over a finite set of places equipped with local
Lagrangian Tate splittings and localization homomorphisms whose global sum vanishes. -/
structure GlobalKolyvaginReciprocityLaw (R : Type*) [CommRing R]
    (Hglob : Type*) [AddCommGroup Hglob] [Module R Hglob]
    (Hloc : ℕ → Type*) [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)] where
  /-- Finite ambient set of relevant places containing the Kolyvagin primes under comparison. -/
  places : Finset ℕ
  /-- Local Tate Lagrangian splitting `Hloc v = H_f(v) ⊕ H_tr(v)` at each place `v`. -/
  localSplit : ∀ v : ℕ, LocalTateDualitySplitting R (Hloc v)
  /-- Global-to-local restriction homomorphism `loc_v : Hglob →ₗ[R] Hloc v`. -/
  loc : ∀ v : ℕ, Hglob →ₗ[R] Hloc v
  /-- Global reciprocity law `∑_{v ∈ places} ⟨loc_v κ, loc_v η⟩_v = 0` for all `κ, η ∈ Hglob`. -/
  sum_localPairing_eq_zero :
    ∀ κ η : Hglob, ∑ v ∈ places, (localSplit v).pairing (loc v κ) (loc v η) = 0

section GlobalSelmer

variable {R : Type*} [CommRing R] {Hglob : Type*} [AddCommGroup Hglob] [Module R Hglob]
  {Hloc : ℕ → Type*} [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]
  (𝒢 : GlobalKolyvaginReciprocityLaw R Hglob Hloc)
/-- Base (unramified) Selmer submodule `H^1_ℱ`: `loc_v x ∈ H_f(v)` at every `v ∈ places`. -/
def selmerBase : Submodule R Hglob where
  carrier := {x : Hglob | ∀ v ∈ 𝒢.places, 𝒢.loc v x ∈ (𝒢.localSplit v).finiteSub}
  add_mem' hx hy v hv := (map_add (𝒢.loc v) _ _).symm ▸ Submodule.add_mem _ (hx v hv) (hy v hv)
  zero_mem' v _ := (map_zero (𝒢.loc v)).symm ▸ Submodule.zero_mem _
  smul_mem' r x hx v hv := (map_smul (𝒢.loc v) r x).symm ▸ Submodule.smul_mem _ r (hx v hv)
/-- `L`-relaxed Selmer submodule `H^1_{ℱ^L}`: unramified outside `L`, unrestricted on `L`. -/
def selmerRelaxed (L : Finset ℕ) : Submodule R Hglob where
  carrier := {x : Hglob | ∀ v ∈ 𝒢.places, v ∉ L → 𝒢.loc v x ∈ (𝒢.localSplit v).finiteSub}
  add_mem' hx hy v hv hnotL :=
    (map_add (𝒢.loc v) _ _).symm ▸ Submodule.add_mem _ (hx v hv hnotL) (hy v hv hnotL)
  zero_mem' v _ _ := (map_zero (𝒢.loc v)).symm ▸ Submodule.zero_mem _
  smul_mem' r x hx v hv hnotL :=
    (map_smul (𝒢.loc v) r x).symm ▸ Submodule.smul_mem _ r (hx v hv hnotL)
/-- `L`-strict Selmer submodule `H^1_{ℱ_L}`: unramified outside `L` and locally zero on `L`. -/
def selmerStrict (L : Finset ℕ) : Submodule R Hglob where
  carrier := {x : Hglob |
    (∀ v ∈ 𝒢.places, v ∉ L → 𝒢.loc v x ∈ (𝒢.localSplit v).finiteSub) ∧
      ∀ ℓ ∈ L, ℓ ∈ 𝒢.places → 𝒢.loc ℓ x = 0}
  add_mem' hx hy := ⟨fun v hv hnotL =>
        (map_add (𝒢.loc v) _ _).symm ▸ Submodule.add_mem _ (hx.1 v hv hnotL) (hy.1 v hv hnotL),
      fun ℓ hℓ hℓp => by rw [map_add, hx.2 ℓ hℓ hℓp, hy.2 ℓ hℓ hℓp, add_zero]⟩
  zero_mem' := ⟨fun v _ _ => (map_zero (𝒢.loc v)).symm ▸ Submodule.zero_mem _,
    fun _ _ _ => map_zero _⟩
  smul_mem' r x hx :=
    ⟨fun v hv hnotL => (map_smul (𝒢.loc v) r x).symm ▸ Submodule.smul_mem _ r (hx.1 v hv hnotL),
      fun ℓ hℓ hℓp => by rw [map_smul, hx.2 ℓ hℓ hℓp, smul_zero]⟩
/-- `L`-transverse Kolyvagin Selmer submodule `H^1_{ℱ(L)}` (Mazur–Rubin Definition 4.1.1). -/
def selmerTransverse (L : Finset ℕ) : Submodule R Hglob where
  carrier := {x : Hglob |
    (∀ v ∈ 𝒢.places, v ∉ L → 𝒢.loc v x ∈ (𝒢.localSplit v).finiteSub) ∧
      ∀ ℓ ∈ L, ℓ ∈ 𝒢.places → 𝒢.loc ℓ x ∈ (𝒢.localSplit ℓ).transverseSub}
  add_mem' hx hy := ⟨fun v hv hnotL =>
        (map_add (𝒢.loc v) _ _).symm ▸ Submodule.add_mem _ (hx.1 v hv hnotL) (hy.1 v hv hnotL),
      fun ℓ hℓ hℓp =>
        (map_add (𝒢.loc ℓ) _ _).symm ▸ Submodule.add_mem _ (hx.2 ℓ hℓ hℓp) (hy.2 ℓ hℓ hℓp)⟩
  zero_mem' := ⟨fun v _ _ => (map_zero (𝒢.loc v)).symm ▸ Submodule.zero_mem _,
    fun ℓ _ _ => (map_zero (𝒢.loc ℓ)).symm ▸ Submodule.zero_mem _⟩
  smul_mem' r x hx :=
    ⟨fun v hv hnotL => (map_smul (𝒢.loc v) r x).symm ▸ Submodule.smul_mem _ r (hx.1 v hv hnotL),
      fun ℓ hℓ hℓp => (map_smul (𝒢.loc ℓ) r x).symm ▸ Submodule.smul_mem _ r (hx.2 ℓ hℓ hℓp)⟩
/-- Mazur–Rubin Lemma 4.1.7(i): `H^1_ℱ ∩ H^1_{ℱ(L)} = H^1_{ℱ_L}` by `H_f(ℓ) ∩ H_tr(ℓ) = 0`. -/
theorem selmerBase_inf_selmerTransverse_eq_selmerStrict (L : Finset ℕ) :
    selmerBase 𝒢 ⊓ selmerTransverse 𝒢 L = selmerStrict 𝒢 L := by
  ext x
  simp only [Submodule.mem_inf]
  refine ⟨fun ⟨hbase, htr⟩ => ⟨fun v hv _ => hbase v hv, fun ℓ hℓ hℓp => ?_⟩,
    fun ⟨hout, hin⟩ => ⟨fun v hv => ?_, ⟨hout, fun ℓ hℓ hℓp => ?_⟩⟩⟩
  · have hdisj := disjoint_iff.mp (𝒢.localSplit ℓ).isCompl_sub.disjoint
    have hbot : 𝒢.loc ℓ x ∈ (⊥ : Submodule R (Hloc ℓ)) := hdisj ▸ ⟨hbase ℓ hℓp, htr.2 ℓ hℓ hℓp⟩
    exact (Submodule.mem_bot R).mp hbot
  · exact if hvL : v ∈ L then (hin v hvL hv).symm ▸ Submodule.zero_mem _ else hout v hv hvL
  · exact (hin ℓ hℓ hℓp).symm ▸ Submodule.zero_mem _
/-- Global reciprocity collapse onto `L`: for `κ ∈ selmerRelaxed 𝒢 L` and `η ∈ selmerBase 𝒢`,
`∑ ℓ ∈ 𝒢.places.filter (· ∈ L), ⟨loc_ℓ κ, loc_ℓ η⟩_ℓ = 0`. -/
theorem sum_localPairing_eq_zero_on_kolyvagin_set {L : Finset ℕ} {κ η : Hglob}
    (hκ : κ ∈ selmerRelaxed 𝒢 L) (hη : η ∈ selmerBase 𝒢) : ∑ ℓ ∈ 𝒢.places.filter (fun v => v ∈ L),
      (𝒢.localSplit ℓ).pairing (𝒢.loc ℓ κ) (𝒢.loc ℓ η) = 0 := by
  have htot := 𝒢.sum_localPairing_eq_zero κ η
  rw [← Finset.sum_filter_add_sum_filter_not 𝒢.places (fun v => v ∈ L)] at htot
  have hout : ∑ v ∈ 𝒢.places.filter (fun v => v ∉ L),
      (𝒢.localSplit v).pairing (𝒢.loc v κ) (𝒢.loc v η) = 0 := Finset.sum_eq_zero fun v hv => by
      simp only [Finset.mem_filter] at hv
      exact ((𝒢.localSplit v).mem_finiteSub_iff_orthog (𝒢.loc v κ)).mp
        (hκ v hv.1 hv.2) (𝒢.loc v η) (hη v hv.1)
  rw [hout, add_zero] at htot
  exact htot
/-- Single-prime Kolyvagin orthogonality: `⟨loc_ℓ κ, loc_ℓ η⟩_ℓ = 0`. -/
theorem single_prime_kolyvagin_pairing_eq_zero {ℓ : ℕ} (hℓ : ℓ ∈ 𝒢.places) {κ η : Hglob}
    (hκ : κ ∈ selmerTransverse 𝒢 {ℓ}) (hη : η ∈ selmerBase 𝒢) :
    (𝒢.localSplit ℓ).pairing (𝒢.loc ℓ κ) (𝒢.loc ℓ η) = 0 := by
  have hsum := sum_localPairing_eq_zero_on_kolyvagin_set 𝒢 hκ.1 hη
  have hfilt : 𝒢.places.filter (fun v => v ∈ ({ℓ} : Finset ℕ)) = {ℓ} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hℓ, h⟩⟩
  rw [hfilt, Finset.sum_singleton] at hsum
  exact hsum
/-- Two-prime Kolyvagin reciprocity transfer (`n = ℓ₁ ℓ₂`, `ℓ₁ ≠ ℓ₂`). -/
theorem two_prime_kolyvagin_reciprocity_transfer {ℓ₁ ℓ₂ : ℕ} (h₁ : ℓ₁ ∈ 𝒢.places)
    (h₂ : ℓ₂ ∈ 𝒢.places) (hne : ℓ₁ ≠ ℓ₂) {κ η : Hglob}
    (hκ : κ ∈ selmerTransverse 𝒢 {ℓ₁, ℓ₂}) (hη : η ∈ selmerBase 𝒢) :
    (𝒢.localSplit ℓ₁).pairing (𝒢.loc ℓ₁ κ) (𝒢.loc ℓ₁ η) =
      -(𝒢.localSplit ℓ₂).pairing (𝒢.loc ℓ₂ κ) (𝒢.loc ℓ₂ η) := by
  have hsum := sum_localPairing_eq_zero_on_kolyvagin_set 𝒢 hκ.1 hη
  have hfilt : 𝒢.places.filter (fun v => v ∈ ({ℓ₁, ℓ₂} : Finset ℕ)) = {ℓ₁, ℓ₂} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨h.elim (fun e => e.symm ▸ h₁) (fun e => e.symm ▸ h₂), h⟩⟩
  rw [hfilt, Finset.sum_pair hne] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

end GlobalSelmer

/-- Quantitative Mazur–Rubin Selmer exponent bound at a Kolyvagin prime `ℓ`: if
`κ ∈ selmerTransverse 𝒢 {ℓ}` has local singular image `(p ^ j : ZMod (p ^ k)) • e_+`, then
`p ^ j` annihilates `loc_ℓ(η)` for every global Selmer class `η ∈ selmerBase 𝒢`. -/
theorem selmerBase_annihilated_at_kolyvagin_prime_of_transverse_pow
    {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) {k : ℕ}
    {Hglob : Type*} [AddCommGroup Hglob] [Module (ZMod (p ^ k)) Hglob]
    {T : Type*} [AddCommGroup T] [Module (ZMod (p ^ k)) T]
    (E : KolyvaginInvolutionEndomorphism (ZMod (p ^ k)) T)
    (𝒢 : GlobalKolyvaginReciprocityLaw (ZMod (p ^ k)) Hglob (fun _ => LocalKolyvaginCohomology E))
    {ℓ j : ℕ} (hℓ : ℓ ∈ 𝒢.places) (hsplit : 𝒢.localSplit ℓ = kolyvaginLocalTateSplitting E hodd)
    {κ : Hglob} (hκ : κ ∈ selmerTransverse 𝒢 {ℓ})
    (hκloc : 𝒢.loc ℓ κ = (0, E.kerFrobSubOneEquiv hodd ((p ^ j : ℕ) : ZMod (p ^ k))))
    {η : Hglob} (hη : η ∈ selmerBase 𝒢) : ((p ^ j : ℕ) : ZMod (p ^ k)) • 𝒢.loc ℓ η = 0 := by
  have hpair := single_prime_kolyvagin_pairing_eq_zero 𝒢 hℓ hκ hη
  have hηf : 𝒢.loc ℓ η ∈ (𝒢.localSplit ℓ).finiteSub := hη ℓ hℓ
  rw [hsplit] at hpair hηf
  change (𝒢.loc ℓ η).2 = 0 at hηf
  change kolyvaginLocalTatePairing E hodd (𝒢.loc ℓ κ) (𝒢.loc ℓ η) = 0 at hpair
  rw [hκloc, kolyvaginLocalTatePairing_apply, map_zero, zero_mul, LinearEquiv.symm_apply_apply,
    zero_sub, neg_eq_zero] at hpair
  have h1 : E.cokerFrobSubOneEquiv hodd (((p ^ j : ℕ) : ZMod (p ^ k)) • (𝒢.loc ℓ η).1) = 0 := by
    rw [map_smul, smul_eq_mul, hpair]
  have hfst : ((p ^ j : ℕ) : ZMod (p ^ k)) • (𝒢.loc ℓ η).1 = 0 :=
    (E.cokerFrobSubOneEquiv hodd).injective (h1.trans (map_zero _).symm)
  refine Prod.ext hfst ?_
  change ((p ^ j : ℕ) : ZMod (p ^ k)) • (𝒢.loc ℓ η).2 = 0
  rw [hηf, smul_zero]
/-- Unit-generator specialization (`j = 0`): if `κ ∈ selmerTransverse 𝒢 {ℓ}` generates `H^1_tr(ℓ)`
up to a unit in `ZMod (p ^ k)`, then `selmerBase 𝒢 = selmerStrict 𝒢 {ℓ}`. -/
theorem selmerBase_eq_selmerStrict_of_transverse_unit {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) {k : ℕ}
    {Hglob : Type*} [AddCommGroup Hglob] [Module (ZMod (p ^ k)) Hglob]
    {T : Type*} [AddCommGroup T] [Module (ZMod (p ^ k)) T]
    (E : KolyvaginInvolutionEndomorphism (ZMod (p ^ k)) T)
    (𝒢 : GlobalKolyvaginReciprocityLaw (ZMod (p ^ k)) Hglob (fun _ => LocalKolyvaginCohomology E))
    {ℓ : ℕ} (hℓ : ℓ ∈ 𝒢.places) (hsplit : 𝒢.localSplit ℓ = kolyvaginLocalTateSplitting E hodd)
    {κ : Hglob} (hκ : κ ∈ selmerTransverse 𝒢 {ℓ}) (u : (ZMod (p ^ k))ˣ)
    (hκloc : 𝒢.loc ℓ κ = (0, E.kerFrobSubOneEquiv hodd (u : ZMod (p ^ k)))) :
    selmerBase 𝒢 = selmerStrict 𝒢 {ℓ} := by
  ext η
  refine ⟨fun hη => ⟨fun v hv _ => hη v hv, fun q hq _ => ?_⟩, fun ⟨hout, hin⟩ v hv => ?_⟩
  · rw [Finset.mem_singleton.mp hq]
    let κ' : Hglob := ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) • κ
    have hker_smul : ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) •
        E.kerFrobSubOneEquiv hodd (u : ZMod (p ^ k)) =
        E.kerFrobSubOneEquiv hodd ((p ^ 0 : ℕ) : ZMod (p ^ k)) := by
      rw [← map_smul, smul_eq_mul, Units.inv_mul, pow_zero, Nat.cast_one]
    have hκ'loc : 𝒢.loc ℓ κ' = (0, E.kerFrobSubOneEquiv hodd ((p ^ 0 : ℕ) : ZMod (p ^ k))) := by
      rw [map_smul, hκloc, Prod.smul_mk, smul_zero, hker_smul]
    simpa only [pow_zero, Nat.cast_one, one_smul] using
      selmerBase_annihilated_at_kolyvagin_prime_of_transverse_pow hodd E 𝒢 hℓ hsplit
        (Submodule.smul_mem _ _ hκ) hκ'loc hη
  · by_cases hvℓ : v = ℓ
    · subst hvℓ
      rw [hin v (Finset.mem_singleton_self v) hv]
      exact Submodule.zero_mem _
    · exact hout v hv (Finset.notMem_singleton.mpr hvℓ)
/-- Place-dependent sign map `+id` at `ℓ₁` and `-id` away from `ℓ₁`. -/
def twoPrimeSignLinearMap (R : Type*) [CommRing R] (ℓ₁ v : ℕ) : R →ₗ[R] R :=
  if v = ℓ₁ then LinearMap.id else -LinearMap.id
private lemma twoPrimeSign_self {R : Type*} [CommRing R] (ℓ₁ : ℕ) (x : R) :
    twoPrimeSignLinearMap R ℓ₁ ℓ₁ x = x := by simp [twoPrimeSignLinearMap]
private lemma twoPrimeSign_of_ne {R : Type*} [CommRing R] {ℓ₁ v : ℕ} (h : v ≠ ℓ₁) (x : R) :
    twoPrimeSignLinearMap R ℓ₁ v x = -x := by simp [twoPrimeSignLinearMap, h]
/-- Antidiagonal two-place restriction homomorphism realizing global reciprocity over `{ℓ₁, ℓ₂}`. -/
noncomputable def twoPrimeGlobalLoc {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) {k : ℕ} {T : Type*}
    [AddCommGroup T] [Module (ZMod (p ^ k)) T]
    (E : KolyvaginInvolutionEndomorphism (ZMod (p ^ k)) T) (ℓ₁ v : ℕ) :
    (ZMod (p ^ k) × ZMod (p ^ k)) →ₗ[ZMod (p ^ k)] LocalKolyvaginCohomology E := LinearMap.prod
    ((E.cokerFrobSubOneEquiv hodd).symm.toLinearMap.comp
      (LinearMap.fst (ZMod (p ^ k)) (ZMod (p ^ k)) (ZMod (p ^ k))))
    ((E.kerFrobSubOneEquiv hodd).toLinearMap.comp
      ((twoPrimeSignLinearMap (ZMod (p ^ k)) ℓ₁ v).comp
        (LinearMap.snd (ZMod (p ^ k)) (ZMod (p ^ k)) (ZMod (p ^ k)))))
private lemma twoPrimeGlobalLoc_apply {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) {k : ℕ} {T : Type*}
    [AddCommGroup T] [Module (ZMod (p ^ k)) T]
    (E : KolyvaginInvolutionEndomorphism (ZMod (p ^ k)) T) (ℓ₁ v : ℕ)
    (ab : ZMod (p ^ k) × ZMod (p ^ k)) :
    twoPrimeGlobalLoc hodd E ℓ₁ v ab = ((E.cokerFrobSubOneEquiv hodd).symm ab.1,
        E.kerFrobSubOneEquiv hodd (twoPrimeSignLinearMap (ZMod (p ^ k)) ℓ₁ v ab.2)) := rfl
/-- Two-prime `{7, 19}` global reciprocity producer associated to any involution `E`. -/
noncomputable def twoPrimeReciprocityOfInvolution {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) {k : ℕ}
    {T : Type*} [AddCommGroup T] [Module (ZMod (p ^ k)) T]
    (E : KolyvaginInvolutionEndomorphism (ZMod (p ^ k)) T) :
    GlobalKolyvaginReciprocityLaw (ZMod (p ^ k)) (ZMod (p ^ k) × ZMod (p ^ k))
      (fun _ => LocalKolyvaginCohomology E) where
  places := {7, 19}
  localSplit := fun _ => kolyvaginLocalTateSplitting E hodd
  loc := twoPrimeGlobalLoc hodd E 7
  sum_localPairing_eq_zero := fun κ η => by
    have hne : (7 : ℕ) ≠ 19 := by decide
    have h19 : (19 : ℕ) ≠ 7 := by decide
    rw [Finset.sum_pair hne]
    change kolyvaginLocalTatePairing E hodd (twoPrimeGlobalLoc hodd E 7 7 κ)
        (twoPrimeGlobalLoc hodd E 7 7 η) +
      kolyvaginLocalTatePairing E hodd (twoPrimeGlobalLoc hodd E 7 19 κ)
        (twoPrimeGlobalLoc hodd E 7 19 η) = 0
    rw [kolyvaginLocalTatePairing_apply, kolyvaginLocalTatePairing_apply]
    simp only [twoPrimeGlobalLoc_apply, twoPrimeSign_self, twoPrimeSign_of_ne h19,
      LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
    ring
/-- Ground producer 1 for `GlobalKolyvaginReciprocityLaw`: `p = 3`, level `k`, on `{7, 19}`. -/
noncomputable def modThreeTwoPrimeReciprocity (k : ℕ) :
    GlobalKolyvaginReciprocityLaw (ZMod (3 ^ k)) (ZMod (3 ^ k) × ZMod (3 ^ k))
      (fun _ => LocalKolyvaginCohomology (diagonalInvolutionEndomorphism (ZMod (3 ^ k)))) :=
  @twoPrimeReciprocityOfInvolution 3 ⟨Nat.prime_three⟩ (by decide) k _ _ _
    (diagonalInvolutionEndomorphism (ZMod (3 ^ k)))
/-- Ground producer 2 for `GlobalKolyvaginReciprocityLaw`: general odd prime `p` on `{7, 19}`. -/
noncomputable def oddPrimeTwoPrimeReciprocity (p : ℕ) [Fact p.Prime] (hodd : p ≠ 2) (k : ℕ) :
    GlobalKolyvaginReciprocityLaw (ZMod (p ^ k)) (ZMod (p ^ k) × ZMod (p ^ k))
      (fun _ => LocalKolyvaginCohomology (shearedInvolutionEndomorphism (ZMod (p ^ k)))) :=
  twoPrimeReciprocityOfInvolution hodd (shearedInvolutionEndomorphism (ZMod (p ^ k)))
/-- Non-triviality of individual local reciprocity terms on `modThreeTwoPrimeReciprocity`. -/
theorem modThreeTwoPrimeReciprocity_local_pairings_nonzero {k : ℕ} (hk : 1 ≤ k) :
    let 𝒢 := modThreeTwoPrimeReciprocity k
    ((0, 1) : ZMod (3 ^ k) × ZMod (3 ^ k)) ∈ selmerTransverse 𝒢 {7, 19} ∧
      ((1, 0) : ZMod (3 ^ k) × ZMod (3 ^ k)) ∈ selmerBase 𝒢 ∧
      (𝒢.localSplit 7).pairing (𝒢.loc 7 (0, 1)) (𝒢.loc 7 (1, 0)) ≠ 0 ∧
      (𝒢.localSplit 19).pairing (𝒢.loc 19 (0, 1)) (𝒢.loc 19 (1, 0)) ≠ 0 := by
  have h1lt : 1 < 3 ^ k := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hk) (by decide)
  have h1ne0 : (1 : ZMod (3 ^ k)) ≠ 0 := fun h0 => Nat.not_lt.mpr
    (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 1 (3 ^ k)).mp (by simpa using h0))) h1lt
  have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hodd3 : (3 : ℕ) ≠ 2 := by decide
  let E3 := diagonalInvolutionEndomorphism (ZMod (3 ^ k))
  have hp (v : ℕ) : ((modThreeTwoPrimeReciprocity k).localSplit v).pairing
      ((modThreeTwoPrimeReciprocity k).loc v (0, 1))
      ((modThreeTwoPrimeReciprocity k).loc v (1, 0)) =
      -twoPrimeSignLinearMap (ZMod (3 ^ k)) 7 v 1 := by
    change @kolyvaginLocalTatePairing 3 h3 k _ _ _ E3 hodd3
      (@twoPrimeGlobalLoc 3 h3 hodd3 k _ _ _ E3 7 v (0, 1))
      (@twoPrimeGlobalLoc 3 h3 hodd3 k _ _ _ E3 7 v (1, 0)) = _
    rw [@kolyvaginLocalTatePairing_apply 3 h3 k _ _ _ E3 hodd3]
    simp [twoPrimeGlobalLoc_apply]
  refine ⟨⟨fun _ hv hnot => False.elim (hnot hv), fun _ _ _ => by
      change (E3.cokerFrobSubOneEquiv hodd3).symm 0 = 0
      exact map_zero _⟩, fun v _ => by
      change E3.kerFrobSubOneEquiv hodd3 (twoPrimeSignLinearMap (ZMod (3 ^ k)) 7 v 0) = 0
      rw [map_zero, map_zero], ?_, ?_⟩
  · rw [hp 7, twoPrimeSign_self]
    exact neg_ne_zero.mpr h1ne0
  · have h19 : (19 : ℕ) ≠ 7 := by decide
    rw [hp 19, twoPrimeSign_of_ne h19, neg_neg]
    exact h1ne0

/-! ### Section 5. Sharpness Counterexamples (`p = 2` and Trivial Frobenius Class `Frob = 1`) -/

/-- Non-cyclicity of `(Fin 2 → R) ⧸ N` whenever `N = ⊥` over any nontrivial commutative ring `R`. -/
theorem finTwo_quot_bot_not_cyclic {R : Type*} [CommRing R] [Nontrivial R]
    {N : Submodule R (Fin 2 → R)} (hN : N = ⊥) :
    ¬ ∃ g : (Fin 2 → R) ⧸ N, Submodule.span R {g} = ⊤ := by
  rintro ⟨g, hspan⟩
  rcases Submodule.Quotient.mk_surjective N g with ⟨v, rfl⟩
  rcases Submodule.mem_span_singleton.mp (hspan.symm ▸ (Submodule.mem_top :
    Submodule.Quotient.mk (![1, 0] : Fin 2 → R) ∈ ⊤)) with ⟨a, ha⟩
  rcases Submodule.mem_span_singleton.mp (hspan.symm ▸ (Submodule.mem_top :
    Submodule.Quotient.mk (![0, 1] : Fin 2 → R) ∈ ⊤)) with ⟨b, hb⟩
  change Submodule.Quotient.mk (p := N) (a • v) = Submodule.Quotient.mk ![1, 0] at ha
  change Submodule.Quotient.mk (p := N) (b • v) = Submodule.Quotient.mk ![0, 1] at hb
  rw [Submodule.Quotient.eq, hN, Submodule.mem_bot, sub_eq_zero] at ha hb
  have ha0 : a * v 0 = 1 := congrFun ha 0
  have ha1 : a * v 1 = 0 := congrFun ha 1
  have hb1 : b * v 1 = 1 := congrFun hb 1
  have hv1 : v 1 = 0 := calc
    v 1 = (a * v 0) * v 1 := by rw [ha0, one_mul]
    _ = v 0 * (a * v 1) := by ring
    _ = 0 := by rw [ha1, mul_zero]
  rw [hv1, mul_zero] at hb1
  exact zero_ne_one hb1
/-- Sharpness 1a (`p = 2`): on `Fin 2 → ZMod 2`, `τ - id = 0` because `-2 = 0` in `ZMod 2`. -/
theorem charTwo_frobSubOne_eq_zero : (diagonalInvolutionEndomorphism (ZMod 2)).frobSubOne = 0 := by
  let E2 := diagonalInvolutionEndomorphism (ZMod 2)
  refine LinearMap.ext fun v => ?_
  rw [← E2.coordEquiv.apply_symm_apply v, E2.frobSubOne_coordEquiv]
  have h2 : (-2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]
  exact map_zero E2.coordEquiv
/-- Sharpness 1b (`p = 2`): `(Fin 2 → ZMod 2) ⧸ range(τ - 1)` is NOT cyclic over `ZMod 2`. -/
theorem charTwo_cokerFrobSubOne_not_cyclic : ¬ ∃ g : (Fin 2 → ZMod 2) ⧸
        LinearMap.range (diagonalInvolutionEndomorphism (ZMod 2)).frobSubOne,
      Submodule.span (ZMod 2) {g} = ⊤ :=
  finTwo_quot_bot_not_cyclic (by rw [charTwo_frobSubOne_eq_zero, LinearMap.range_zero])
/-- Sharpness 1c (`p = 2`): Mazur–Rubin's map `φ_ℓ^fs` vanishes on `(ZMod 2) ^ 2`. -/
theorem charTwo_finiteSingularMap_eq_zero :
    finiteSingularMap (diagonalInvolutionEndomorphism (ZMod 2)) = 0 := by
  let E2 := diagonalInvolutionEndomorphism (ZMod 2)
  refine LinearMap.ext fun q => Subtype.ext ?_
  rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩
  dsimp only [finiteSingularMap]
  rw [Submodule.liftQ_apply]
  change E2.frobPlusOne v = 0
  rw [← E2.coordEquiv.apply_symm_apply v, E2.frobPlusOne_coordEquiv]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]
  exact map_zero E2.coordEquiv
/-- Sharpness 1d (`p = 2`): `finiteSingularMap` fails to be bijective at `p = 2`. -/
theorem charTwo_finiteSingularMap_not_bijective :
    ¬ Function.Bijective (finiteSingularMap (diagonalInvolutionEndomorphism (ZMod 2))) := by
  intro hbij
  have h01 : Submodule.Quotient.mk (![1, 0] : Fin 2 → ZMod 2) ≠
      (0 : (Fin 2 → ZMod 2) ⧸
        LinearMap.range (diagonalInvolutionEndomorphism (ZMod 2)).frobSubOne) := fun heq => by
    rw [Submodule.Quotient.mk_eq_zero, charTwo_frobSubOne_eq_zero, LinearMap.range_zero,
      Submodule.mem_bot] at heq
    exact one_ne_zero (congrFun heq 0)
  refine h01 (hbij.injective ?_)
  rw [charTwo_finiteSingularMap_eq_zero, map_zero]
  rfl
/-- Sharpness 1e (`p = 2`, arbitrary `k ≥ 1`): `ker(τ - 1)` on `Fin 2 → ZMod (2 ^ k)` is NOT
isomorphic to `ZMod (2 ^ k)` because `![0, 2 ^ (k - 1)]` is an extra `2`-torsion element. -/
theorem charTwoPow_kerFrobSubOne_not_rank_one {k : ℕ} (hk : 1 ≤ k) : ¬ Nonempty (LinearMap.ker
        (diagonalInvolutionEndomorphism (ZMod (2 ^ k))).frobSubOne ≃ₗ[ZMod (2 ^ k)]
        ZMod (2 ^ k)) := by
  rintro ⟨e⟩
  let E2 := diagonalInvolutionEndomorphism (ZMod (2 ^ k))
  let c : ZMod (2 ^ k) := ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k))
  let w : Fin 2 → ZMod (2 ^ k) := E2.coordEquiv (0, c)
  have hw_ker : w ∈ LinearMap.ker E2.frobSubOne := by
    rw [LinearMap.mem_ker, E2.frobSubOne_coordEquiv]
    have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    have h2c : (2 : ZMod (2 ^ k)) * c = 0 := by
      change ((2 : ℕ) : ZMod (2 ^ k)) * ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) = 0
      norm_cast
      rw [hpow, ZMod.natCast_self]
    rw [neg_mul, h2c, neg_zero]
    exact map_zero E2.coordEquiv
  have hw_ne : w ≠ 0 := fun h0 => by
    have hc0 : ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) = 0 := congrFun h0 1
    exact Nat.not_lt.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
      ((ZMod.natCast_eq_zero_iff _ _).mp hc0))
      (Nat.pow_lt_pow_right (by decide) (Nat.sub_lt hk (by decide)))
  have hgen (u : LinearMap.ker E2.frobSubOne) : (e u) • e.symm 1 = u := by
    rw [← map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]
  let u1 : LinearMap.ker E2.frobSubOne := ⟨E2.plusGen, LinearMap.mem_ker.mpr
    (by simp [KolyvaginInvolutionEndomorphism.frobSubOne, E2.involution_plusGen])⟩
  let u2 : LinearMap.ker E2.frobSubOne := ⟨w, hw_ker⟩
  have hu2 := hgen u2
  have hg0 : e u1 * (e.symm 1).1 0 = 1 := congrFun (congrArg Subtype.val (hgen u1)) 0
  have hw0 : e u2 * (e.symm 1).1 0 = 0 := congrFun (congrArg Subtype.val hu2) 0
  have heu2 : e u2 = 0 := calc
    e u2 = e u2 * (e u1 * (e.symm 1).1 0) := by rw [hg0, mul_one]
    _ = e u1 * (e u2 * (e.symm 1).1 0) := by ring
    _ = 0 := by rw [hw0, mul_zero]
  rw [heu2, zero_smul] at hu2
  exact hw_ne (congrArg Subtype.val hu2.symm)
/-- Sharpness 2a (`Frob = 1`): `coker(Frob - 1)` is free of rank `2` (`≃ₗ Fin 2 → ZMod (p ^ k)`). -/
noncomputable def identityFrobCokerEquiv (p k : ℕ) : ((Fin 2 → ZMod (p ^ k)) ⧸
      LinearMap.range ((LinearMap.id : (Fin 2 → ZMod (p ^ k)) →ₗ[ZMod (p ^ k)] _) -
        LinearMap.id)) ≃ₗ[ZMod (p ^ k)] (Fin 2 → ZMod (p ^ k)) :=
  Submodule.quotEquivOfEqBot _ (by rw [sub_self, LinearMap.range_zero])
/-- Sharpness 2b (`Frob = 1`): for every prime `p` and `k ≥ 1`, `coker(Frob - 1)` is NOT cyclic. -/
theorem identityFrob_coker_not_cyclic (p : ℕ) [hp : Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ g : (Fin 2 → ZMod (p ^ k)) ⧸
        LinearMap.range ((LinearMap.id : (Fin 2 → ZMod (p ^ k)) →ₗ[ZMod (p ^ k)] _) -
          LinearMap.id), Submodule.span (ZMod (p ^ k)) {g} = ⊤ := by
  have h1lt : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hk) hp.out.one_lt⟩
  exact @finTwo_quot_bot_not_cyclic (ZMod (p ^ k)) _ (@ZMod.nontrivial (p ^ k) h1lt) _
    (by rw [sub_self, LinearMap.range_zero])
/-- Characteristic polynomial of the identity `2 × 2` Frobenius matrix equals `(X - 1) ^ 2`. -/
theorem identityFrob_charpoly (R : Type*) [CommRing R] [Nontrivial R] :
    (1 : Matrix (Fin 2) (Fin 2) R).charpoly = (Polynomial.X - 1) ^ 2 := by
  rw [Matrix.charpoly_fin_two]
  have htr : (1 : Matrix (Fin 2) (Fin 2) R).trace = 2 := by simp [Matrix.trace]
  rw [htr, Matrix.det_one]
  simp only [map_ofNat, map_one]
  ring
/-- Sharpness 2c (`Frob = 1`): the divided-characteristic-polynomial operator `R(X) = X - 1`
evaluated at `Frob = id` is NOT bijective on `Fin 2 → ZMod (p ^ k)` for `1 ≤ k`. -/
theorem identityFrob_dividedCharpoly_not_bijective (p : ℕ) [hp : Fact p.Prime] {k : ℕ}
    (hk : 1 ≤ k) : ¬ Function.Bijective (Polynomial.aeval
        (LinearMap.id : (Fin 2 → ZMod (p ^ k)) →ₗ[ZMod (p ^ k)] (Fin 2 → ZMod (p ^ k)))
        (Polynomial.X - 1 : Polynomial (ZMod (p ^ k)))) := by
  have hz : Polynomial.aeval
      (LinearMap.id : (Fin 2 → ZMod (p ^ k)) →ₗ[ZMod (p ^ k)] (Fin 2 → ZMod (p ^ k)))
      (Polynomial.X - 1 : Polynomial (ZMod (p ^ k))) = 0 := LinearMap.ext fun _ => by simp
  rw [hz]
  intro hbij
  have h1lt : 1 < p ^ k := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hk) hp.out.one_lt
  have h1ne0 : (1 : ZMod (p ^ k)) ≠ 0 := fun h0 => Nat.not_lt.mpr
    (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 1 (p ^ k)).mp (by simpa using h0))) h1lt
  exact h1ne0 (congrFun (hbij.injective rfl : (![1, 0] : Fin 2 → ZMod (p ^ k)) = 0) 0)

/-- Closed `0`-binder ground producer 1 for `KolyvaginInvolutionEndomorphism`. -/
def closedDiagInvolutionModThree :
    KolyvaginInvolutionEndomorphism (ZMod 3) (Fin 2 → ZMod 3) :=
  diagonalInvolutionEndomorphism (ZMod 3)

/-- Closed `0`-binder ground producer 2 for `KolyvaginInvolutionEndomorphism`. -/
def closedShearedInvolutionModNine :
    KolyvaginInvolutionEndomorphism (ZMod 9) (Fin 2 → ZMod 9) :=
  shearedInvolutionEndomorphism (ZMod 9)

/-- Closed `0`-binder ground producer 1 for `FrobeniusInvolutionRealization`. -/
def closedModThreeFrobeniusLevelOne :
    FrobeniusInvolutionRealization 3 1 (Fin 2 → ZMod (3 ^ 1)) :=
  modThreeDiagFrobeniusRealization 1

/-- Closed `0`-binder ground producer 2 for `FrobeniusInvolutionRealization`. -/
def closedModFiveShearedFrobeniusLevelTwo :
    FrobeniusInvolutionRealization 5 2 (Fin 2 → ZMod (5 ^ 2)) :=
  @oddPrimeShearedFrobeniusRealization 5 ⟨Nat.prime_five⟩ (by decide) 2

/-- Closed `0`-binder ground producer 1 for `LocalTateDualitySplitting`. -/
noncomputable def closedModThreeLocalTateLevelOne : LocalTateDualitySplitting (ZMod (3 ^ 1))
    (LocalKolyvaginCohomology (diagonalInvolutionEndomorphism (ZMod (3 ^ 1)))) :=
  modThreeLocalTateSplitting 1

/-- Closed `0`-binder ground producer 2 for `LocalTateDualitySplitting`. -/
noncomputable def closedModFiveShearedLocalTateLevelTwo : LocalTateDualitySplitting (ZMod (5 ^ 2))
    (LocalKolyvaginCohomology (shearedInvolutionEndomorphism (ZMod (5 ^ 2)))) :=
  @oddPrimeShearedLocalTateSplitting 5 ⟨Nat.prime_five⟩ (by decide) 2

/-- Closed `0`-binder ground producer 1 for `GlobalKolyvaginReciprocityLaw`. -/
noncomputable def closedModThreeReciprocityLevelOne :
    GlobalKolyvaginReciprocityLaw (ZMod (3 ^ 1)) (ZMod (3 ^ 1) × ZMod (3 ^ 1))
      (fun _ => LocalKolyvaginCohomology (diagonalInvolutionEndomorphism (ZMod (3 ^ 1)))) :=
  modThreeTwoPrimeReciprocity 1

/-- Closed `0`-binder ground producer 2 for `GlobalKolyvaginReciprocityLaw`. -/
noncomputable def closedModFiveReciprocityLevelTwo :
    GlobalKolyvaginReciprocityLaw (ZMod (5 ^ 2)) (ZMod (5 ^ 2) × ZMod (5 ^ 2))
      (fun _ => LocalKolyvaginCohomology (shearedInvolutionEndomorphism (ZMod (5 ^ 2)))) :=
  @oddPrimeTwoPrimeReciprocity 5 ⟨Nat.prime_five⟩ (by decide) 2

end NumberTheory.IwasawaTheory.ChebotarevKolyvagin
