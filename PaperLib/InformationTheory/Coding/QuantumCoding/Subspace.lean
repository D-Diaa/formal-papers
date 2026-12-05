module

public import PaperLib.InformationTheory.Coding.QuantumCoding.Basic
public import PaperLib.InformationTheory.UnitaryDesign.QuditPauli

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Symplectic Trace-Orthogonality, Abelian Stabilizer Lifting, and Stabilizer QECCs

This module develops the finite-field stabilizer subspace framework for quantum error-correcting
codes over prime-power alphabets `F` of characteristic `p`:

1. **Symplectic trace-orthogonality (`PaperLib.QuantumCoding.symplecticTraceOrth`)**: the
   `ZMod p`-submodule `S₀^{⊥_s}` of vectors `(x, y)` orthogonal to `S₀` under
   `quditSymplecticTrace p x b - quditSymplecticTrace p a y`, together with its exact dimension law
   `finrank (ZMod p) S₀ + finrank (ZMod p) (symplecticTraceOrth p S₀) = 2 * n * finrank (ZMod p) F`.
2. **Stabilizer subspaces and exact projector dimension
   (`PaperLib.QuantumCoding.stabilizerSubspace`,
   `PaperLib.QuantumCoding.finrank_stabilizerSubspace`)**: the joint `+1`-eigenspace of a subgroup
   `S ≤ Matrix.quditPauliGroup α β (Fin n)` with no nontrivial scalar multiples of the identity,
   proved via the Hermitian idempotent projector `|S|⁻¹ ∑ U` to have exact complex dimension
   `|F| ^ n / |S|`.
3. **Isotropic lifting and stabilizer distance/purity
   (`PaperLib.QuantumCoding.isotropicStabilizer`,
   `PaperLib.QuantumCoding.isQECC_stabilizerSubspace_of_card_eq`,
   `PaperLib.QuantumCoding.isPureQECC_stabilizerSubspace_of_card_eq`,
   `PaperLib.QuantumCoding.not_isPureQECC_stabilizerSubspace_of_exists_mem`)**: lifting any
   isotropic `ZMod p`-subspace `S₀ ≤ symplecticTraceOrth p S₀` via phase-adjusted generators
   (`stabilizerGenerator`) to an abelian subgroup of `Matrix.quditPauliGroup α β (Fin n)` of
   cardinality `|S₀|`, establishing the Knill–Laflamme conditions from minimum symplectic weight on
   `S₀^{⊥_s} \ S₀`, purity from minimum symplectic weight on `S₀^{⊥_s} \ {0}`, and impurity from
   nonzero elements of `S₀` of weight `< d`.

## Main declarations

- `PaperLib.QuantumCoding.symplecticTraceOrth`, `PaperLib.QuantumCoding.symplecticTraceOrth_def`,
  `PaperLib.QuantumCoding.mem_symplecticTraceOrth_iff`,
  `PaperLib.QuantumCoding.finrank_add_finrank_symplecticTraceOrth`,
  `PaperLib.QuantumCoding.finrank_le_of_le_symplecticTraceOrth`.
- `PaperLib.QuantumCoding.stabilizerSubspace`, `PaperLib.QuantumCoding.stabilizerSubspace_def`,
  `PaperLib.QuantumCoding.mem_stabilizerSubspace_iff`,
  `PaperLib.QuantumCoding.finrank_stabilizerSubspace`.
- `PaperLib.QuantumCoding.stabilizerGenerator`, `PaperLib.QuantumCoding.isotropicStabilizer`,
  `PaperLib.QuantumCoding.exists_abelian_stabilizer_of_isotropic`,
  `PaperLib.QuantumCoding.isQECC_stabilizerSubspace_of_card_eq`,
  `PaperLib.QuantumCoding.isPureQECC_stabilizerSubspace_of_card_eq`,
  `PaperLib.QuantumCoding.not_isPureQECC_stabilizerSubspace_of_exists_mem`.
-/

public section

open scoped InnerProductSpace Matrix

namespace PaperLib.QuantumCoding

/-! ### Symplectic Trace-Orthogonality -/

section SymplecticTraceOrth

/-- Left `ZMod p`-homogeneity of `Matrix.quditSymplecticTrace`. -/
theorem quditSymplecticTrace_smul_left {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {n : ℕ} (c : ZMod p) (a b : Fin n → F) :
    Matrix.quditSymplecticTrace p (c • a) b = c * Matrix.quditSymplecticTrace p a b := by
  simp only [Matrix.quditSymplecticTrace_def, Pi.smul_apply, smul_mul_assoc, map_smul,
    smul_eq_mul, Finset.mul_sum]

/-- Right `ZMod p`-homogeneity of `Matrix.quditSymplecticTrace`. -/
theorem quditSymplecticTrace_smul_right {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {n : ℕ} (c : ZMod p) (a b : Fin n → F) :
    Matrix.quditSymplecticTrace p a (c • b) = c * Matrix.quditSymplecticTrace p a b := by
  simp only [Matrix.quditSymplecticTrace_def, Pi.smul_apply, mul_smul_comm, map_smul,
    smul_eq_mul, Finset.mul_sum]

/-- Symplectic trace-orthogonal complement `S₀^{⊥_s}` of a `ZMod p`-subspace
`S₀ ≤ (Fin n → F) × (Fin n → F)` with respect to the symplectic field-trace pairing
`(x, y), (a, b) ↦ tr(x · b) - tr(a · y)`. -/
def symplecticTraceOrth (p : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {n : ℕ}
    (S₀ : Submodule (ZMod p) ((Fin n → F) × (Fin n → F))) :
    Submodule (ZMod p) ((Fin n → F) × (Fin n → F)) where
  carrier := {xy | ∀ ab ∈ S₀,
    Matrix.quditSymplecticTrace p xy.1 ab.2 = Matrix.quditSymplecticTrace p ab.1 xy.2}
  zero_mem' := fun ab _ ↦ by simp
  add_mem' := fun {x y} hx hy ab hab ↦ by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.quditSymplecticTrace_add_left,
      Matrix.quditSymplecticTrace_add_right, hx ab hab, hy ab hab]
  smul_mem' := fun c {x} hx ab hab ↦ by
    simp only [Prod.smul_fst, Prod.smul_snd, quditSymplecticTrace_smul_left,
      quditSymplecticTrace_smul_right, hx ab hab]

/-- Definitional expansion of `PaperLib.QuantumCoding.symplecticTraceOrth`. -/
theorem symplecticTraceOrth_def {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {n : ℕ}
    (S₀ : Submodule (ZMod p) ((Fin n → F) × (Fin n → F))) :
    (symplecticTraceOrth p S₀ : Set ((Fin n → F) × (Fin n → F))) =
      {xy | ∀ ab ∈ S₀,
        Matrix.quditSymplecticTrace p xy.1 ab.2 = Matrix.quditSymplecticTrace p ab.1 xy.2} := by
  rfl

/-- Membership in `symplecticTraceOrth p S₀`: `(x, y)` belongs to `symplecticTraceOrth p S₀` iff
`quditSymplecticTrace p x ab.2 = quditSymplecticTrace p ab.1 y` for every `ab ∈ S₀`. -/
@[grind =]
theorem mem_symplecticTraceOrth_iff {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {n : ℕ}
    {S₀ : Submodule (ZMod p) ((Fin n → F) × (Fin n → F))}
    {xy : (Fin n → F) × (Fin n → F)} :
    xy ∈ symplecticTraceOrth p S₀ ↔
      ∀ ab ∈ S₀,
        Matrix.quditSymplecticTrace p xy.1 ab.2 = Matrix.quditSymplecticTrace p ab.1 xy.2 := by
  rfl

private noncomputable def symplecticPairing (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (n : ℕ) :
    LinearMap.BilinForm (ZMod p) ((Fin n → F) × (Fin n → F)) :=
  LinearMap.mk₂ (ZMod p)
    (fun xy uv ↦
      Matrix.quditSymplecticTrace p xy.1 uv.2 - Matrix.quditSymplecticTrace p uv.1 xy.2)
    (fun xy₁ xy₂ uv ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Matrix.quditSymplecticTrace_add_left,
        Matrix.quditSymplecticTrace_add_right]
      ring)
    (fun c xy uv ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, quditSymplecticTrace_smul_left,
        quditSymplecticTrace_smul_right, smul_eq_mul]
      ring)
    (fun xy uv₁ uv₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Matrix.quditSymplecticTrace_add_left,
        Matrix.quditSymplecticTrace_add_right]
      ring)
    (fun c xy uv ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, quditSymplecticTrace_smul_left,
        quditSymplecticTrace_smul_right, smul_eq_mul]
      ring)

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F] {n : ℕ}

private lemma symplecticPairing_flip_ker_eq_bot [Finite F] :
    LinearMap.ker (symplecticPairing p F n).flip = ⊥ := by
  classical
  rw [Submodule.eq_bot_iff]
  rintro ⟨x, y⟩ hxy
  rw [LinearMap.mem_ker] at hxy
  have hsymp : ∀ a b : Fin n → F,
      Matrix.quditSymplecticTrace p a y = Matrix.quditSymplecticTrace p x b := fun a b ↦ by
    have h0 := LinearMap.congr_fun hxy (a, b)
    exact sub_eq_zero.mp h0
  have hy : y = 0 := by
    ext j
    refine (traceForm_nondegenerate (ZMod p) F).2 (y j) fun c ↦ ?_
    have h0 := hsymp (Pi.single j c) 0
    rw [Matrix.quditSymplecticTrace_zero_right, Matrix.quditSymplecticTrace_def,
      Finset.sum_eq_single j] at h0
    · simpa [Algebra.traceForm_apply] using h0
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hx : x = 0 := by
    ext j
    refine (traceForm_nondegenerate (ZMod p) F).1 (x j) fun c ↦ ?_
    have h0 := (hsymp 0 (Pi.single j c)).symm
    rw [Matrix.quditSymplecticTrace_zero_left, Matrix.quditSymplecticTrace_def,
      Finset.sum_eq_single j] at h0
    · simpa [Algebra.traceForm_apply] using h0
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  exact Prod.ext hx hy

/-- **Symplectic trace-orthogonal dimension formula**: over a finite field `F` of prime
characteristic `p`, any `ZMod p`-subspace `S₀ ≤ (Fin n → F) × (Fin n → F)` satisfies
`finrank (ZMod p) S₀ + finrank (ZMod p) (symplecticTraceOrth p S₀) = 2 * n * finrank (ZMod p) F`.
-/
theorem finrank_add_finrank_symplecticTraceOrth [Finite F]
    (S₀ : Submodule (ZMod p) ((Fin n → F) × (Fin n → F))) :
    Module.finrank (ZMod p) S₀ + Module.finrank (ZMod p) (symplecticTraceOrth p S₀) =
      2 * n * Module.finrank (ZMod p) F := by
  let B := (symplecticPairing p F n).flip
  let Φ : ((Fin n → F) × (Fin n → F)) →ₗ[ZMod p] Module.Dual (ZMod p) S₀ :=
    S₀.subtype.dualMap.comp B
  have hBinj : Function.Injective B := LinearMap.ker_eq_bot.mp symplecticPairing_flip_ker_eq_bot
  have hBsurj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).mp hBinj
  obtain ⟨π, hπ⟩ := S₀.subtype.exists_leftInverse_of_injective (by simp)
  have hdualsurj : Function.Surjective S₀.subtype.dualMap := fun f ↦
    ⟨f.comp π, LinearMap.ext fun v ↦ congrArg f (LinearMap.congr_fun hπ v)⟩
  have hΦsurj : Function.Surjective Φ := hdualsurj.comp hBsurj
  have hker : LinearMap.ker Φ = symplecticTraceOrth p S₀ := by
    ext xy
    rw [LinearMap.mem_ker, mem_symplecticTraceOrth_iff]
    constructor
    · intro h ab hab
      have h0 := LinearMap.congr_fun h ⟨ab, hab⟩
      have h1 : Matrix.quditSymplecticTrace p ab.1 xy.2 -
          Matrix.quditSymplecticTrace p xy.1 ab.2 = 0 := h0
      exact (sub_eq_zero.mp h1).symm
    · intro h
      ext ⟨ab, hab⟩
      change Matrix.quditSymplecticTrace p ab.1 xy.2 -
          Matrix.quditSymplecticTrace p xy.1 ab.2 = 0
      exact sub_eq_zero.mpr (h ab hab).symm
  have hrn := Φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hΦsurj, finrank_top, Subspace.dual_finrank_eq, hker] at hrn
  rw [hrn]
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Every isotropic `ZMod p`-subspace `S₀ ≤ symplecticTraceOrth p S₀` has `ZMod p`-dimension at
most `n * finrank (ZMod p) F`. -/
theorem finrank_le_of_le_symplecticTraceOrth [Finite F]
    {S₀ : Submodule (ZMod p) ((Fin n → F) × (Fin n → F))}
    (hiso : S₀ ≤ symplecticTraceOrth p S₀) :
    Module.finrank (ZMod p) S₀ ≤ n * Module.finrank (ZMod p) F := by
  have hmono := Submodule.finrank_mono hiso
  have hadd := finrank_add_finrank_symplecticTraceOrth (p := p) S₀
  have hle : 2 * Module.finrank (ZMod p) S₀ ≤ 2 * (n * Module.finrank (ZMod p) F) := by
    linarith
  exact Nat.le_of_mul_le_mul_left hle (by decide)

end SymplecticTraceOrth

/-! ### Stabilizer Subspaces and Projector Dimension -/

section StabilizerSubspace

variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] {α β : Module.Basis I (ZMod p) F} {n : ℕ}

/-- The stabilizer code subspace `stabilizerSubspace S` of a subgroup
`S ≤ Matrix.quditPauliGroup α β (Fin n)`: the joint `+1`-eigenspace of all operators `U ∈ S` acting
on `EuclideanSpace ℂ (Fin n → I → ZMod p)`. -/
def stabilizerSubspace (S : Subgroup (Matrix.quditPauliGroup α β (Fin n))) :
    Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p)) where
  carrier := { ψ | ∀ U ∈ S,
    ((U.1 : Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ).toEuclideanLin ψ = ψ) }
  zero_mem' := fun U _ ↦ by simp
  add_mem' := fun hx hy U hU ↦ by rw [map_add, hx U hU, hy U hU]
  smul_mem' := fun c x hx U hU ↦ by rw [map_smul, hx U hU]

/-- Definitional expansion of `PaperLib.QuantumCoding.stabilizerSubspace`. -/
theorem stabilizerSubspace_def (S : Subgroup (Matrix.quditPauliGroup α β (Fin n))) :
    (stabilizerSubspace S : Set (EuclideanSpace ℂ (Fin n → I → ZMod p))) =
      { ψ | ∀ U ∈ S,
        ((U.1 : Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ).toEuclideanLin ψ = ψ) } := by
  rfl

/-- Membership in `stabilizerSubspace S`. -/
@[grind =]
theorem mem_stabilizerSubspace_iff (S : Subgroup (Matrix.quditPauliGroup α β (Fin n)))
    (ψ : EuclideanSpace ℂ (Fin n → I → ZMod p)) :
    ψ ∈ stabilizerSubspace S ↔
      ∀ U ∈ S, (U.1 : Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ).toEuclideanLin ψ =
        ψ := by
  rfl

private noncomputable def pMat (U : Matrix.quditPauliGroup α β (Fin n)) :
    Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ :=
  (U.1 : Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ)

private lemma pMat_one : pMat (1 : Matrix.quditPauliGroup α β (Fin n)) = 1 := rfl

private lemma pMat_mul (U V : Matrix.quditPauliGroup α β (Fin n)) :
    pMat (U * V) = pMat U * pMat V := rfl

private lemma pMat_inv (U : Matrix.quditPauliGroup α β (Fin n)) : pMat (U⁻¹) = (pMat U)ᴴ := rfl

private lemma pMat_pow (U : Matrix.quditPauliGroup α β (Fin n)) (k : ℕ) :
    pMat (U ^ k) = pMat U ^ k := by
  induction k with
  | zero => exact pMat_one
  | succ k ih => rw [pow_succ, pow_succ, pMat_mul, ih]

private lemma pMat_mul_conjTranspose (U : Matrix.quditPauliGroup α β (Fin n)) :
    pMat U * (pMat U)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.1.2

private lemma finite_quditPauliGroup (hαβ : FiniteField.IsTraceDualBasis p α β) :
    Finite (Matrix.quditPauliGroup α β (Fin n)) := by
  classical
  let f : ZMod (2 * p) × (Fin n → F) × (Fin n → F) →
      Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ :=
    fun r_ab ↦ (Matrix.quditHalfPhase p ^ r_ab.1.val) • Matrix.quditPauli α β r_ab.2.1 r_ab.2.2
  have hinj : Function.Injective (pMat (α := α) (β := β) (n := n)) :=
    fun U V h ↦ Subtype.ext (Subtype.ext h)
  refine Finite.of_injective
    (fun U : Matrix.quditPauliGroup α β (Fin n) ↦ (⟨pMat U, by
      obtain ⟨r, a, b, hU⟩ := (Matrix.mem_quditPauliGroup_iff hαβ).mp U.2
      exact ⟨(r, a, b), hU.symm⟩⟩ : Set.range f))
    (fun U V h ↦ hinj (congrArg (Subtype.val : Set.range f → _) h))

private noncomputable def stabilizerProjector
    (S : Subgroup (Matrix.quditPauliGroup α β (Fin n))) [Fintype S] :
    Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ :=
  (Fintype.card S : ℂ)⁻¹ • ∑ U : S, pMat (U : Matrix.quditPauliGroup α β (Fin n))

private lemma stabilizerProjector_isHermitian
    (S : Subgroup (Matrix.quditPauliGroup α β (Fin n))) [Fintype S] :
    (stabilizerProjector S).IsHermitian := by
  rw [Matrix.IsHermitian, stabilizerProjector, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum]
  have hstar : star (Fintype.card S : ℂ)⁻¹ = (Fintype.card S : ℂ)⁻¹ := by
    rw [star_inv₀, RCLike.star_def, Complex.conj_natCast]
  rw [hstar]
  congr 1
  have hterm : ∀ U : S, (pMat (U : Matrix.quditPauliGroup α β (Fin n)))ᴴ =
      pMat ((U⁻¹ : S) : Matrix.quditPauliGroup α β (Fin n)) := fun U ↦
    (pMat_inv (U : Matrix.quditPauliGroup α β (Fin n))).symm
  simp_rw [hterm]
  exact Fintype.sum_equiv (Equiv.inv S) _ _ (fun _ ↦ rfl)

private lemma mul_stabilizerProjector_eq_self
    (S : Subgroup (Matrix.quditPauliGroup α β (Fin n))) [Fintype S] (V : S) :
    pMat (V : Matrix.quditPauliGroup α β (Fin n)) * stabilizerProjector S =
      stabilizerProjector S := by
  rw [stabilizerProjector, Matrix.mul_smul, Finset.mul_sum]
  congr 1
  have hterm : ∀ U : S,
      pMat (V : Matrix.quditPauliGroup α β (Fin n)) *
          pMat (U : Matrix.quditPauliGroup α β (Fin n)) =
        pMat ((V * U : S) : Matrix.quditPauliGroup α β (Fin n)) := fun U ↦ rfl
  simp_rw [hterm]
  exact Fintype.sum_equiv (Equiv.mulLeft V) _ _ (fun _ ↦ rfl)

private lemma stabilizerProjector_mul_self
    (S : Subgroup (Matrix.quditPauliGroup α β (Fin n))) [Fintype S] :
    stabilizerProjector S * stabilizerProjector S = stabilizerProjector S := by
  have hc0 : (Fintype.card S : ℂ) ≠ 0 := by
    exact_mod_cast (@Fintype.card_pos S _ ⟨1⟩).ne'
  calc stabilizerProjector S * stabilizerProjector S
      = ((Fintype.card S : ℂ)⁻¹ •
          ∑ U : S, pMat (U : Matrix.quditPauliGroup α β (Fin n))) * stabilizerProjector S := rfl
    _ = (Fintype.card S : ℂ)⁻¹ •
          ∑ U : S, (pMat (U : Matrix.quditPauliGroup α β (Fin n)) * stabilizerProjector S) := by
        rw [Matrix.smul_mul, Finset.sum_mul]
    _ = (Fintype.card S : ℂ)⁻¹ • ∑ _U : S, stabilizerProjector S := by
        rw [Finset.sum_congr rfl fun U _ ↦ mul_stabilizerProjector_eq_self S U]
    _ = stabilizerProjector S := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
          inv_mul_cancel₀ hc0, one_smul]

private lemma toEuclideanLin_mul {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) (x : EuclideanSpace ℂ m) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma range_toEuclideanLin_stabilizerProjector
    (S : Subgroup (Matrix.quditPauliGroup α β (Fin n))) [Fintype S] :
    LinearMap.range (stabilizerProjector S).toEuclideanLin = stabilizerSubspace S := by
  ext ψ
  rw [LinearMap.mem_range, mem_stabilizerSubspace_iff]
  constructor
  · rintro ⟨φ, rfl⟩ U hU
    change (pMat U).toEuclideanLin ((stabilizerProjector S).toEuclideanLin φ) = _
    rw [← toEuclideanLin_mul, mul_stabilizerProjector_eq_self S ⟨U, hU⟩]
  · intro hψ
    refine ⟨ψ, ?_⟩
    rw [stabilizerProjector, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
    have hterm : ∀ U : S, (pMat (U : Matrix.quditPauliGroup α β (Fin n))).toEuclideanLin ψ = ψ :=
      fun U ↦ hψ U.1 U.2
    have hc0 : (Fintype.card S : ℂ) ≠ 0 := by
      exact_mod_cast (@Fintype.card_pos S _ ⟨1⟩).ne'
    rw [Finset.sum_congr rfl fun U _ ↦ hterm U, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc0, one_smul]

private lemma rank_eq_trace_of_isHermitian_idempotent {m : Type*} [Fintype m]
    {P : Matrix m m ℂ} (hH : P.IsHermitian) (hid : P * P = P) :
    (P.rank : ℂ) = P.trace := by
  classical
  let v := hH.eigenvectorBasis
  let μ := hH.eigenvalues
  have h01 : ∀ i : m, μ i = 0 ∨ μ i = 1 := fun i ↦ by
    have hv1 : P.toEuclideanLin (v i) = (μ i : ℂ) • v i := hH.toEuclideanLin_eigenvectorBasis i
    have hv2 : ((μ i : ℂ) * (μ i : ℂ)) • v i = (μ i : ℂ) • v i := by
      calc ((μ i : ℂ) * (μ i : ℂ)) • v i
          = (μ i : ℂ) • ((μ i : ℂ) • v i) := by rw [smul_smul]
        _ = (μ i : ℂ) • P.toEuclideanLin (v i) := by rw [hv1]
        _ = P.toEuclideanLin ((μ i : ℂ) • v i) := by rw [← map_smul]
        _ = P.toEuclideanLin (P.toEuclideanLin (v i)) := by rw [hv1]
        _ = (P * P).toEuclideanLin (v i) := (toEuclideanLin_mul P P (v i)).symm
        _ = (μ i : ℂ) • v i := by rw [hid, hv1]
    have hvne : v i ≠ 0 := v.orthonormal.ne_zero i
    have hceq : (μ i : ℂ) * (μ i : ℂ) = (μ i : ℂ) := smul_left_injective ℂ hvne hv2
    have hreq : μ i * μ i = μ i := Complex.ofReal_injective (by simpa using hceq)
    have hfac : μ i * (μ i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  let s : Finset m := Finset.univ.filter fun i ↦ μ i = 1
  have htr : P.trace = (s.card : ℂ) := by
    have h1 := hH.trace_pow_eq_sum_eigenvalues_pow 1
    simp only [pow_one] at h1
    rw [h1, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases h01 i with hi | hi <;> simp [μ, hi]
  have hrange : LinearMap.range P.toEuclideanLin = Submodule.span ℂ (v '' (s : Set m)) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      have hx : x = ∑ i, ⟪v i, x⟫_ℂ • v i := (v.sum_repr' x).symm
      rw [hx, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_smul, hH.toEuclideanLin_eigenvectorBasis, smul_smul]
      rcases h01 i with hi | hi
      · simp [μ, hi]
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        refine ⟨i, ?_, rfl⟩
        simpa [s] using hi
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨v i, ?_⟩
      have hi1 : μ i = 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
      dsimp only [v, μ] at hi1 ⊢
      rw [hH.toEuclideanLin_eigenvectorBasis, hi1]
      norm_num
  have hrank : P.rank = s.card := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin, hrange, Set.image_eq_range]
    have hli : LinearIndependent ℂ (fun i : s ↦ v i.1) :=
      v.toBasis.linearIndependent.comp (fun i : s ↦ i.1) Subtype.coe_injective
    exact (finrank_span_eq_card hli).trans (Fintype.card_coe s)
  rw [hrank, htr]

end StabilizerSubspace

section StabilizerDim

variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] {α β : Module.Basis I (ZMod p) F} {n : ℕ}

/-- **Exact stabilizer dimension theorem**: for any subgroup
`S ≤ Matrix.quditPauliGroup α β (Fin n)` containing no nontrivial scalar multiples of the identity,
`Module.finrank ℂ (stabilizerSubspace S) = Fintype.card F ^ n / Nat.card S` and
`Nat.card S ∣ Fintype.card F ^ n`. -/
theorem finrank_stabilizerSubspace
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (S : Subgroup (Matrix.quditPauliGroup α β (Fin n)))
    (hscalar : ∀ U ∈ S, (∃ c : ℂ,
      (U.1 : Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ) = c • 1) → U = 1) :
    Nat.card S ∣ Fintype.card F ^ n ∧
      Module.finrank ℂ (stabilizerSubspace S) = Fintype.card F ^ n / Nat.card S := by
  classical
  have _ : Finite (Matrix.quditPauliGroup α β (Fin n)) := finite_quditPauliGroup (n := n) hαβ
  have _ : Finite S := Subtype.finite
  let _ : Fintype S := Fintype.ofFinite S
  let P := stabilizerProjector S
  have hH : P.IsHermitian := stabilizerProjector_isHermitian S
  have hid : P * P = P := stabilizerProjector_mul_self S
  have hrt : (P.rank : ℂ) = P.trace := rank_eq_trace_of_isHermitian_idempotent hH hid
  have hrank_dim : P.rank = Module.finrank ℂ (stabilizerSubspace S) := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin, range_toEuclideanLin_stabilizerProjector]
  have htr : P.trace = (Nat.card S : ℂ)⁻¹ * (Fintype.card F ^ n : ℂ) := by
    dsimp only [P, stabilizerProjector]
    rw [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, Fintype.card_eq_nat_card]
    congr 1
    rw [Finset.sum_eq_single (1 : S)]
    · rw [show ((1 : S) : Matrix.quditPauliGroup α β (Fin n)) = 1 from rfl, pMat_one,
        Matrix.trace_one, Fintype.card_fun, Fintype.card_fun, ZMod.card p]
      have hF : p ^ Fintype.card I = Fintype.card F := by
        rw [← ZMod.card p, ← Fintype.card_fun]
        exact Fintype.card_congr α.equivFun.symm.toEquiv
      rw [hF, Fintype.card_fin]
      push_cast
      rfl
    · intro U _ hU1
      obtain ⟨r, a, b, hU⟩ := (Matrix.mem_quditPauliGroup_iff hαβ).mp U.1.2
      change (pMat U.1).trace = 0
      rw [pMat, hU, Matrix.trace_smul, Matrix.trace_quditPauli, Fintype.card_fin]
      by_cases hab : a = 0 ∧ b = 0
      · exfalso
        apply hU1
        apply Subtype.ext
        refine hscalar U.1 U.2 ⟨Matrix.quditHalfPhase p ^ r.val, ?_⟩
        rw [hU, hab.1, hab.2, Matrix.quditPauli_zero_zero]
      · simp [hab]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hmulC : (Module.finrank ℂ (stabilizerSubspace S) : ℂ) * (Nat.card S : ℂ) =
      (Fintype.card F ^ n : ℂ) := by
    rw [← hrank_dim, hrt, htr]
    have hS0 : (Nat.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (@Nat.card_pos S ⟨1⟩ _).ne'
    field_simp [hS0]
  have hmulN : Module.finrank ℂ (stabilizerSubspace S) * Nat.card S = Fintype.card F ^ n := by
    exact_mod_cast hmulC
  refine ⟨⟨Module.finrank ℂ (stabilizerSubspace S), by rw [← hmulN, mul_comm]⟩, ?_⟩
  rw [← hmulN, Nat.mul_div_cancel _ (@Nat.card_pos S ⟨1⟩ _)]

end StabilizerDim

/-! ### Isotropic Lifting and Stabilizer Distance / Purity -/

section IsotropicLifting

variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I]

private lemma quditPauli_pow {n : ℕ}
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    (a b : Fin n → F) (k : ℕ) :
    (Matrix.quditPauli α β a b) ^ k =
      WeylHeisenberg.rootOfUnity
          (((k * (k - 1) / 2 : ℕ) : ZMod p) * Matrix.quditSymplecticTrace p a b) •
        Matrix.quditPauli α β ((k : ZMod p) • a) ((k : ZMod p) • b) := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, smul_mul_assoc, Matrix.quditPauli_mul hαβ, smul_smul,
      ← WeylHeisenberg.rootOfUnity_add]
    have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
      cases k with
      | zero => simp
      | succ k =>
        rw [show (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring,
          Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
        simp only [Nat.add_sub_cancel]
    have htr : Matrix.quditSymplecticTrace p a ((k : ZMod p) • b) =
        (k : ZMod p) * Matrix.quditSymplecticTrace p a b :=
      quditSymplecticTrace_smul_right (k : ZMod p) a b
    have hsum : (((k * (k - 1) / 2 : ℕ) : ZMod p) * Matrix.quditSymplecticTrace p a b) +
        Matrix.quditSymplecticTrace p a ((k : ZMod p) • b) =
        ((((k + 1) * (k + 1 - 1) / 2 : ℕ) : ZMod p) * Matrix.quditSymplecticTrace p a b) := by
      rw [Nat.add_sub_cancel, htri, htr]
      push_cast
      ring
    rw [hsum, Nat.cast_add, Nat.cast_one, add_smul, add_smul, one_smul, one_smul]

/-- Canonical phase-adjusted Pauli group element for `(a, b)`: multiplies `quditPauli α β a b` by
`quditHalfPhase 2` when `p = 2` and `quditSymplecticTrace 2 a b ≠ 0`, and by `1` otherwise, so that
its `p`-th power is always `1`. -/
noncomputable def stabilizerGenerator (α β : Module.Basis I (ZMod p) F) {n : ℕ}
    (a b : Fin n → F) : Matrix.quditPauliGroup α β (Fin n) :=
  if p = 2 ∧ Matrix.quditSymplecticTrace p a b ≠ 0 then
    ⟨⟨Matrix.quditHalfPhase p • 1, Matrix.quditHalfPhase_smul_one_mem_unitaryGroup p⟩,
      Matrix.quditHalfPhase_one_mem_quditPauliGroup α β (Fin n)⟩ *
      ⟨⟨Matrix.quditPauli α β a b, Matrix.quditPauli_mem_unitaryGroup α β a b⟩,
        Matrix.quditPauli_unitary_mem_quditPauliGroup α β a b⟩
  else
    ⟨⟨Matrix.quditPauli α β a b, Matrix.quditPauli_mem_unitaryGroup α β a b⟩,
      Matrix.quditPauli_unitary_mem_quditPauliGroup α β a b⟩

private lemma stabilizerGenerator_coe_matrix (α β : Module.Basis I (ZMod p) F) {n : ℕ}
    (a b : Fin n → F) :
    ((stabilizerGenerator α β a b).1 :
        Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ) =
      (if p = 2 ∧ Matrix.quditSymplecticTrace p a b ≠ 0 then Matrix.quditHalfPhase p else 1) •
        Matrix.quditPauli α β a b := by
  rw [stabilizerGenerator]
  split_ifs with h
  · change (Matrix.quditHalfPhase p • (1 : Matrix _ _ ℂ)) * Matrix.quditPauli α β a b = _
    rw [smul_mul_assoc, one_mul]
  · simp

private lemma stabilizerGenerator_pow_prime {n : ℕ}
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    (a b : Fin n → F) :
    (stabilizerGenerator α β a b) ^ p = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  change ((stabilizerGenerator α β a b).1 :
      Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ) ^ p = 1
  rw [stabilizerGenerator_coe_matrix, smul_pow, quditPauli_pow hαβ]
  simp only [CharP.cast_eq_zero, zero_smul, Matrix.quditPauli_zero_zero]
  by_cases hp2 : p = 2
  · subst hp2
    have htr_cases : Matrix.quditSymplecticTrace 2 a b = 0 ∨
        Matrix.quditSymplecticTrace 2 a b = 1 := by
      generalize Matrix.quditSymplecticTrace 2 a b = z
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases htr_cases with h0 | h1
    · simp [h0]
    · simp only [true_and, h1, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte,
        Matrix.quditHalfPhase_sq, Nat.add_one_sub_one, Nat.mul_one, smul_smul,
        ← WeylHeisenberg.rootOfUnity_add]
      have h2 : (1 : ZMod 2) + ((2 / 2 : ℕ) : ZMod 2) * 1 = 0 := rfl
      rw [h2, WeylHeisenberg.rootOfUnity_zero, one_smul]
  · have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
    obtain ⟨s, hs⟩ := hodd
    have hdiv : ((p * (p - 1) / 2 : ℕ) : ZMod p) = 0 := by
      rw [show p * (p - 1) / 2 = p * s by
        rw [show p - 1 = 2 * s by omega, show p * (2 * s) = 2 * (p * s) by ring,
          Nat.mul_div_right _ (by omega : 0 < 2)]]
      push_cast
      simp [CharP.cast_eq_zero]
    simp [hp2, hdiv]

private lemma commute_stabilizerGenerator {n : ℕ}
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {a b a' b' : Fin n → F}
    (hcomm : Matrix.quditSymplecticTrace p a' b = Matrix.quditSymplecticTrace p a b') :
    Commute (stabilizerGenerator α β a b) (stabilizerGenerator α β a' b') := by
  classical
  apply Subtype.ext
  apply Subtype.ext
  change ((stabilizerGenerator α β a b).1 :
      Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ) *
      ((stabilizerGenerator α β a' b').1 :
        Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ) =
      ((stabilizerGenerator α β a' b').1 :
        Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ) *
      ((stabilizerGenerator α β a b).1 :
        Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ)
  simp_rw [stabilizerGenerator_coe_matrix, smul_mul_smul_comm]
  rw [Matrix.quditPauli_mul_comm hαβ a b a' b', hcomm, sub_self,
    WeylHeisenberg.rootOfUnity_zero, one_smul, mul_comm]

private def orderedProd {G : Type*} [Monoid G] : ∀ {m : ℕ}, (Fin m → G) → G
  | 0, _ => 1
  | _ + 1, f => f 0 * orderedProd (fun j ↦ f j.succ)

private lemma orderedProd_one {G : Type*} [Monoid G] :
    ∀ (m : ℕ), orderedProd (fun _ : Fin m ↦ (1 : G)) = 1
  | 0 => rfl
  | m + 1 => by simp [orderedProd, orderedProd_one m]

private lemma orderedProd_mem_subgroup {G : Type*} [Group G] (H : Subgroup G) :
    ∀ {m : ℕ} (f : Fin m → G), (∀ j, f j ∈ H) → orderedProd f ∈ H
  | 0, _, _ => H.one_mem
  | _ + 1, f, hf =>
    H.mul_mem (hf 0) (orderedProd_mem_subgroup H (fun j ↦ f j.succ) (fun j ↦ hf j.succ))

private lemma commute_orderedProd_right {G : Type*} [Monoid G] (x : G) :
    ∀ {m : ℕ} (f : Fin m → G), (∀ j, Commute x (f j)) → Commute x (orderedProd f)
  | 0, _, _ => Commute.one_right x
  | _ + 1, f, hf =>
    (hf 0).mul_right (commute_orderedProd_right x (fun j ↦ f j.succ) (fun j ↦ hf j.succ))

private lemma orderedProd_mul_of_commute {G : Type*} [Monoid G] :
    ∀ {m : ℕ} (f g : Fin m → G), (∀ j k, Commute (f j) (g k)) →
      orderedProd f * orderedProd g = orderedProd (fun j ↦ f j * g j)
  | 0, _, _, _ => by simp [orderedProd]
  | _ + 1, f, g, hfg => by
    simp only [orderedProd]
    have hcomm : Commute (g 0) (orderedProd (fun j ↦ f j.succ)) :=
      commute_orderedProd_right (g 0) _ (fun j ↦ (hfg j.succ 0).symm)
    calc (f 0 * orderedProd (fun j ↦ f j.succ)) * (g 0 * orderedProd (fun j ↦ g j.succ))
        = f 0 * (orderedProd (fun j ↦ f j.succ) * g 0) * orderedProd (fun j ↦ g j.succ) := by
          simp only [mul_assoc]
      _ = f 0 * (g 0 * orderedProd (fun j ↦ f j.succ)) * orderedProd (fun j ↦ g j.succ) := by
          rw [hcomm.eq]
      _ = (f 0 * g 0) * (orderedProd (fun j ↦ f j.succ) * orderedProd (fun j ↦ g j.succ)) := by
          simp only [mul_assoc]
      _ = (f 0 * g 0) * orderedProd (fun j ↦ f j.succ * g j.succ) := by
          rw [orderedProd_mul_of_commute _ _ (fun j k ↦ hfg j.succ k.succ)]

private lemma orderedProd_single {G : Type*} [Monoid G] :
    ∀ {m : ℕ} (j : Fin m) (x : G),
      orderedProd (fun k ↦ if k = j then x else (1 : G)) = x
  | 0, j, _ => j.elim0
  | m + 1, ⟨0, hlt⟩, x => by
    have h0 : (⟨0, hlt⟩ : Fin (m + 1)) = 0 := rfl
    rw [h0]
    simp only [orderedProd, ↓reduceIte]
    have htail : (fun j : Fin m ↦ if j.succ = (0 : Fin (m + 1)) then x else (1 : G)) =
        fun _ ↦ 1 := funext fun j ↦ by simp [Fin.succ_ne_zero]
    rw [htail, orderedProd_one m, mul_one]
  | m + 1, ⟨j + 1, hj⟩, x => by
    simp only [orderedProd]
    have h0 : (0 : Fin (m + 1)) ≠ ⟨j + 1, hj⟩ := Fin.ne_of_val_ne (Nat.zero_ne_add_one j)
    rw [ite_eq_right_iff.mpr fun h ↦ (h0 h).elim, one_mul]
    have htail : (fun k : Fin m ↦ if k.succ = ⟨j + 1, hj⟩ then x else (1 : G)) =
        fun k : Fin m ↦ if k = ⟨j, Nat.lt_of_succ_lt_succ hj⟩ then x else 1 :=
      funext fun k ↦ by simp [Fin.ext_iff]
    rw [htail]
    exact orderedProd_single ⟨j, Nat.lt_of_succ_lt_succ hj⟩ x

private lemma orderedProd_stabilizerGenerator_matrix {n : ℕ}
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β) :
    ∀ {m : ℕ} (ab : Fin m → (Fin n → F) × (Fin n → F)) (t : Fin m → ZMod p),
      ∃ ζ : ℂ, ζ ≠ 0 ∧
        pMat (orderedProd (fun j ↦ stabilizerGenerator α β (ab j).1 (ab j).2 ^ (t j).val)) =
          ζ • Matrix.quditPauli α β
            (∑ j : Fin m, (t j) • (ab j).1) (∑ j : Fin m, (t j) • (ab j).2)
  | 0, _, _ => ⟨1, one_ne_zero, by simp [orderedProd, pMat_one]⟩
  | m + 1, ab, t => by
    obtain ⟨ζ, hζ, ih⟩ := orderedProd_stabilizerGenerator_matrix hαβ
      (fun j ↦ ab j.succ) (fun j ↦ t j.succ)
    have hVmat : ∃ η : ℂ, η ≠ 0 ∧
        pMat (stabilizerGenerator α β (ab 0).1 (ab 0).2 ^ (t 0).val) =
          η • Matrix.quditPauli α β ((t 0) • (ab 0).1) ((t 0) • (ab 0).2) := by
      have hV1 : pMat (stabilizerGenerator α β (ab 0).1 (ab 0).2) =
          (if p = 2 ∧ Matrix.quditSymplecticTrace p (ab 0).1 (ab 0).2 ≠ 0
            then Matrix.quditHalfPhase p else 1) •
            Matrix.quditPauli α β (ab 0).1 (ab 0).2 :=
        stabilizerGenerator_coe_matrix α β (ab 0).1 (ab 0).2
      rw [pMat_pow, hV1, smul_pow, quditPauli_pow hαβ, smul_smul, ZMod.natCast_zmod_val]
      refine ⟨_, mul_ne_zero (pow_ne_zero _ ?_) ?_, rfl⟩
      · split_ifs
        · rw [Matrix.quditHalfPhase_def]; exact Complex.exp_ne_zero _
        · exact one_ne_zero
      · rw [WeylHeisenberg.rootOfUnity_def]; exact Complex.exp_ne_zero _
    obtain ⟨η, hη, hVmat⟩ := hVmat
    rw [orderedProd, Fin.sum_univ_succ, Fin.sum_univ_succ, pMat_mul, hVmat, ih,
      smul_mul_smul_comm, Matrix.quditPauli_mul hαβ, smul_smul]
    refine ⟨_, mul_ne_zero (mul_ne_zero hη hζ) ?_, rfl⟩
    rw [WeylHeisenberg.rootOfUnity_def]; exact Complex.exp_ne_zero _

/-- Canonical abelian stabilizer subgroup `isotropicStabilizer α β S₀ ≤ quditPauliGroup α β (Fin n)`
obtained by lifting a `ZMod p`-basis of an isotropic subspace `S₀ ≤ symplecticTraceOrth p S₀`. -/
noncomputable def isotropicStabilizer
    (α β : Module.Basis I (ZMod p) F) {n : ℕ}
    (S₀ : Submodule (ZMod p) ((Fin n → F) × (Fin n → F))) :
    Subgroup (Matrix.quditPauliGroup α β (Fin n)) :=
  let B := Module.finBasis (ZMod p) S₀
  Subgroup.closure (Set.range fun j ↦ stabilizerGenerator α β (B j).1.1 (B j).1.2)

private lemma isotropicStabilizer_lift_props {n : ℕ}
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {S₀ : Submodule (ZMod p) ((Fin n → F) × (Fin n → F))}
    (hiso : S₀ ≤ symplecticTraceOrth p S₀) :
    let S := isotropicStabilizer α β S₀
    (∀ U ∈ S, ∀ V ∈ S, U * V = V * U) ∧
      Nat.card S = Nat.card S₀ ∧
      (∀ U ∈ S, (∃ c : ℂ,
        (U.1 : Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ) = c • 1) → U = 1) ∧
      (∀ ab ∈ S₀, ∃ U ∈ S, ∃ ζ : ℂ, ζ ≠ 0 ∧
        (U.1 : Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ) =
          ζ • Matrix.quditPauli α β ab.1 ab.2) := by
  classical
  let m := Module.finrank (ZMod p) S₀
  let B : Module.Basis (Fin m) (ZMod p) S₀ := Module.finBasis (ZMod p) S₀
  let V : Fin m → Matrix.quditPauliGroup α β (Fin n) :=
    fun j ↦ stabilizerGenerator α β (B j).1.1 (B j).1.2
  have hVcomm : ∀ j k : Fin m, Commute (V j) (V k) := fun j k ↦ by
    refine commute_stabilizerGenerator hαβ ?_
    exact (mem_symplecticTraceOrth_iff.mp (hiso (B j).2) (B k).1 (B k).2).symm
  have hVpow : ∀ j : Fin m, V j ^ p = 1 := fun j ↦
    stabilizerGenerator_pow_prime hαβ (B j).1.1 (B j).1.2
  have hS_comm : ∀ U ∈ isotropicStabilizer α β S₀,
      ∀ W ∈ isotropicStabilizer α β S₀, U * W = W * U := by
    intro U hU W hW
    change Commute U W
    rw [isotropicStabilizer] at hU hW
    refine Subgroup.closure_induction (p := fun U _ ↦ Commute U W) ?_ (Commute.one_left W)
      (fun _ _ _ _ h1 h2 ↦ h1.mul_left h2) (fun _ _ h ↦ h.inv_left) hU
    rintro _ ⟨j, rfl⟩
    refine Subgroup.closure_induction (p := fun W _ ↦ Commute (V j) W) ?_ (Commute.one_right _)
      (fun _ _ _ _ h1 h2 ↦ h1.mul_right h2) (fun _ _ h ↦ h.inv_right) hW
    rintro _ ⟨k, rfl⟩
    exact hVcomm j k
  let liftFun : (Fin m → ZMod p) → Matrix.quditPauliGroup α β (Fin n) :=
    fun t ↦ orderedProd (fun j ↦ V j ^ (t j).val)
  have hlift_zero : liftFun 0 = 1 := by
    simp [liftFun, orderedProd_one]
  have hlift_add : ∀ t s : Fin m → ZMod p, liftFun (t + s) = liftFun t * liftFun s := by
    intro t s
    dsimp only [liftFun]
    rw [orderedProd_mul_of_commute _ _ (fun j k ↦ (hVcomm j k).pow_pow _ _)]
    refine congrArg orderedProd (funext fun j ↦ ?_)
    rw [Pi.add_apply, ← pow_add]
    let q : ℕ := ((t j).val + (s j).val) / p
    have hmod : (t j + s j).val + p * q = (t j).val + (s j).val := by
      rw [ZMod.val_add, Nat.mod_add_div]
    rw [← hmod, pow_add, pow_mul, hVpow j, one_pow, mul_one]
  let liftHom : Multiplicative (Fin m → ZMod p) →* Matrix.quditPauliGroup α β (Fin n) :=
    { toFun := fun t ↦ liftFun t.toAdd
      map_one' := hlift_zero
      map_mul' := fun t s ↦ hlift_add t.toAdd s.toAdd }
  have hrange : liftHom.range = isotropicStabilizer α β S₀ := by
    apply le_antisymm
    · rintro _ ⟨t, rfl⟩
      rw [isotropicStabilizer]
      exact orderedProd_mem_subgroup _ _ fun j ↦
        Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_range.mpr ⟨j, rfl⟩)) _
    · rw [isotropicStabilizer, Subgroup.closure_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨Multiplicative.ofAdd (Pi.single j (1 : ZMod p)), ?_⟩
      change orderedProd
          (fun k : Fin m ↦ V k ^ ((Pi.single j (1 : ZMod p) : Fin m → ZMod p) k).val) =
        V j
      have hfn : (fun k : Fin m ↦ V k ^ ((Pi.single j (1 : ZMod p) : Fin m → ZMod p) k).val) =
          fun k ↦ if k = j then V j else 1 := by
        ext k
        by_cases hkj : k = j
        · subst hkj
          have _ : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
          simp [ZMod.val_one]
        · simp [hkj]
      rw [hfn, orderedProd_single]
  have hmat_univ : ∀ t : Fin m → ZMod p,
      ∃ ζ : ℂ, ζ ≠ 0 ∧ pMat (liftHom (Multiplicative.ofAdd t)) =
        ζ • Matrix.quditPauli α β
          (B.equivFun.symm t).1.1 (B.equivFun.symm t).1.2 := fun t ↦ by
    obtain ⟨ζ, hζ, h⟩ := orderedProd_stabilizerGenerator_matrix hαβ (fun j ↦ (B j).1) t
    have hsum1 : ∑ j : Fin m, (t j) • (B j).1.1 = (B.equivFun.symm t).1.1 := by
      have hB : (B.equivFun.symm t : (Fin n → F) × (Fin n → F)) =
          ∑ j : Fin m, (t j) • (B j).1 := by
        rw [Module.Basis.equivFun_symm_apply]
        simp only [Submodule.coe_sum, SetLike.val_smul]
      simp [Prod.fst_sum]
    have hsum2 : ∑ j : Fin m, (t j) • (B j).1.2 = (B.equivFun.symm t).1.2 := by
      have hB : (B.equivFun.symm t : (Fin n → F) × (Fin n → F)) =
          ∑ j : Fin m, (t j) • (B j).1 := by
        rw [Module.Basis.equivFun_symm_apply]
        simp only [Submodule.coe_sum, SetLike.val_smul]
      simp [Prod.snd_sum]
    rw [hsum1, hsum2] at h
    exact ⟨ζ, hζ, h⟩
  have hscalar : ∀ U ∈ isotropicStabilizer α β S₀, (∃ c : ℂ,
      (U.1 : Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ) = c • 1) → U = 1 := by
    intro U hU ⟨c, hc⟩
    rw [← hrange] at hU
    obtain ⟨t, rfl⟩ := hU
    obtain ⟨ζ, hζ, hUmat⟩ := hmat_univ t.toAdd
    change pMat (liftHom t) = _ at hUmat
    change pMat (liftHom t) = c • 1 at hc
    rw [hc] at hUmat
    have hxy0 : (B.equivFun.symm t.toAdd).1 = (0, 0) := by
      by_contra hne
      have hrepr := congrArg (fun M ↦ (Matrix.quditPauliBasis hαβ (Fin n)).repr M
        (B.equivFun.symm t.toAdd).1) hUmat
      rw [map_smul, map_smul, ← Matrix.quditPauli_zero_zero α β,
        ← Matrix.quditPauliBasis_apply hαβ (0, 0), ← Matrix.quditPauliBasis_apply hαβ _,
        Module.Basis.repr_self, Module.Basis.repr_self] at hrepr
      simp only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_same,
        Finsupp.single_apply] at hrepr
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim] at hrepr
      exact hζ hrepr.symm
    have ht0 : t.toAdd = 0 := by
      apply B.equivFun.symm.injective
      exact Subtype.ext (by simpa [Prod.zero_eq_mk] using hxy0)
    have hmt : t = 1 := by
      change Multiplicative.ofAdd t.toAdd = 1
      rw [ht0, ofAdd_zero]
    rw [hmt, map_one]
  have hinj : Function.Injective liftHom := by
    rw [injective_iff_map_eq_one]
    intro t ht
    by_contra hne
    have h0 : liftHom t = 1 := ht
    have hne' : t.toAdd ≠ 0 := fun h ↦ hne (by
      change Multiplicative.ofAdd t.toAdd = 1
      rw [h, ofAdd_zero])
    have hxy0 : (B.equivFun.symm t.toAdd).1 ≠ (0, 0) := fun h ↦ hne' (by
      apply B.equivFun.symm.injective
      exact Subtype.ext (by simpa [Prod.zero_eq_mk] using h))
    obtain ⟨ζ, hζ, hUmat⟩ := hmat_univ t.toAdd
    change pMat (liftHom t) = _ at hUmat
    rw [h0, pMat_one] at hUmat
    have h1 : (1 : Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ) =
        Matrix.quditPauliBasis hαβ (Fin n) (0, 0) := by
      simp
    have hrepr := congrArg (fun M ↦ (Matrix.quditPauliBasis hαβ (Fin n)).repr M
      (B.equivFun.symm t.toAdd).1) hUmat
    rw [h1, map_smul, ← Matrix.quditPauliBasis_apply hαβ _,
      Module.Basis.repr_self, Module.Basis.repr_self] at hrepr
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_same,
      Finsupp.single_apply] at hrepr
    rw [ite_eq_right_iff.mpr fun h ↦ (hxy0 h.symm).elim] at hrepr
    exact hζ hrepr.symm
  have hcard : Nat.card (isotropicStabilizer α β S₀) = Nat.card S₀ := by
    rw [← hrange]
    have heq : Nat.card liftHom.range = Nat.card (Multiplicative (Fin m → ZMod p)) :=
      Nat.card_congr (Equiv.ofInjective _ hinj).symm
    rw [heq]
    exact Nat.card_congr B.equivFun.symm.toEquiv
  have hex : ∀ ab ∈ S₀, ∃ U ∈ isotropicStabilizer α β S₀, ∃ ζ : ℂ, ζ ≠ 0 ∧
      (U.1 : Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ) =
        ζ • Matrix.quditPauli α β ab.1 ab.2 := by
    intro ab hab
    let t := B.equivFun ⟨ab, hab⟩
    refine ⟨liftHom (Multiplicative.ofAdd t), hrange ▸ ⟨Multiplicative.ofAdd t, rfl⟩, ?_⟩
    obtain ⟨ζ, hζ, hUmat⟩ := hmat_univ t
    have heq : (B.equivFun.symm t).1 = ab := by
      simp [t]
    rw [heq] at hUmat
    exact ⟨ζ, hζ, hUmat⟩
  exact ⟨hS_comm, hcard, hscalar, hex⟩

private lemma stabilizer_knillLaflamme [DecidableEq F] {n d : ℕ}
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {S₀ : Submodule (ZMod p) ((Fin n → F) × (Fin n → F))}
    {S : Subgroup (Matrix.quditPauliGroup α β (Fin n))}
    (hex : ∀ ab ∈ S₀, ∃ U ∈ S, ∃ ζ : ℂ, ζ ≠ 0 ∧
      (U.1 : Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ) =
        ζ • Matrix.quditPauli α β ab.1 ab.2)
    (hdist : ∀ a b : Fin n → F,
      (a, b) ∈ symplecticTraceOrth p S₀ → (a, b) ∉ S₀ → d ≤ symplecticWeight a b) :
    ∀ a b : Fin n → F, symplecticWeight a b < d →
      ∃ c : ℂ, ∀ u ∈ stabilizerSubspace S, ∀ v ∈ stabilizerSubspace S,
        ⟪u, (Matrix.quditPauli α β a b).toEuclideanLin v⟫_ℂ = c * ⟪u, v⟫_ℂ := by
  intro a b hw
  by_cases hab : (a, b) ∈ S₀
  · obtain ⟨U, hU, ζ, hζ, hUmat⟩ := hex (a, b) hab
    refine ⟨ζ⁻¹, fun u _ v hv ↦ ?_⟩
    have hvU : (pMat U).toEuclideanLin v = v :=
      (mem_stabilizerSubspace_iff S v).mp hv U hU
    have hEv : (Matrix.quditPauli α β a b).toEuclideanLin v = ζ⁻¹ • v := by
      calc (Matrix.quditPauli α β a b).toEuclideanLin v
          = (ζ⁻¹ • (ζ • Matrix.quditPauli α β a b)).toEuclideanLin v := by
            rw [smul_smul, inv_mul_cancel₀ hζ, one_smul]
        _ = (ζ⁻¹ • pMat U).toEuclideanLin v := by rw [← hUmat]; rfl
        _ = ζ⁻¹ • (pMat U).toEuclideanLin v := by rw [map_smul, LinearMap.smul_apply]
        _ = ζ⁻¹ • v := by rw [hvU]
    rw [hEv, inner_smul_right]
  · have hnot : (a, b) ∉ symplecticTraceOrth p S₀ := fun horth ↦
      Nat.not_le_of_lt hw (hdist a b horth hab)
    rw [mem_symplecticTraceOrth_iff, not_forall] at hnot
    obtain ⟨cd, hcd⟩ := hnot
    rw [not_imp] at hcd
    obtain ⟨hcdS₀, hneq⟩ := hcd
    have hneq' : Matrix.quditSymplecticTrace p a cd.2 ≠ Matrix.quditSymplecticTrace p cd.1 b :=
      hneq
    obtain ⟨U, hU, w, _, hUmat⟩ := hex cd hcdS₀
    let E := Matrix.quditPauli α β a b
    let ω := WeylHeisenberg.rootOfUnity
      (Matrix.quditSymplecticTrace p a cd.2 - Matrix.quditSymplecticTrace p cd.1 b)
    have hω_ne : ω ≠ 1 := by
      rw [ne_eq, WeylHeisenberg.rootOfUnity_eq_one_iff, sub_eq_zero]
      exact hneq'
    have hconj : pMat U * E * (pMat U)ᴴ = ω • E := by
      have hcommE : pMat U * E = ω • (E * pMat U) := by
        change (U.1 : Matrix _ _ ℂ) * E = ω • (E * (U.1 : Matrix _ _ ℂ))
        rw [hUmat, smul_mul_assoc, Matrix.quditPauli_mul_comm hαβ cd.1 cd.2 a b,
          smul_comm w ω, ← mul_smul_comm]
      rw [hcommE, smul_mul_assoc, Matrix.mul_assoc, pMat_mul_conjTranspose, Matrix.mul_one]
    refine ⟨0, fun u hu v hv ↦ ?_⟩
    have hUinv : U⁻¹ ∈ S := S.inv_mem hU
    have hu' : (pMat U)ᴴ.toEuclideanLin u = u := by
      rw [← pMat_inv U]
      exact (mem_stabilizerSubspace_iff S u).mp hu U⁻¹ hUinv
    have hv' : (pMat U)ᴴ.toEuclideanLin v = v := by
      rw [← pMat_inv U]
      exact (mem_stabilizerSubspace_iff S v).mp hv U⁻¹ hUinv
    have hinner : ⟪u, E.toEuclideanLin v⟫_ℂ = ω * ⟪u, E.toEuclideanLin v⟫_ℂ := by
      calc ⟪u, E.toEuclideanLin v⟫_ℂ
          = ⟪(pMat U)ᴴ.toEuclideanLin u,
              E.toEuclideanLin ((pMat U)ᴴ.toEuclideanLin v)⟫_ℂ := by rw [hu', hv']
        _ = ⟪(pMat U).toEuclideanLin.adjoint u,
              E.toEuclideanLin ((pMat U)ᴴ.toEuclideanLin v)⟫_ℂ := by
            rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
        _ = ⟪u, (pMat U).toEuclideanLin
              (E.toEuclideanLin ((pMat U)ᴴ.toEuclideanLin v))⟫_ℂ := by
            rw [LinearMap.adjoint_inner_left]
        _ = ⟪u, (pMat U * E * (pMat U)ᴴ).toEuclideanLin v⟫_ℂ := by
            simp only [toEuclideanLin_mul]
        _ = ⟪u, (ω • E).toEuclideanLin v⟫_ℂ := by rw [hconj]
        _ = ω * ⟪u, E.toEuclideanLin v⟫_ℂ := by
            rw [map_smul, LinearMap.smul_apply, inner_smul_right]
    have hzero : (1 - ω) * ⟪u, E.toEuclideanLin v⟫_ℂ = 0 := by linear_combination hinner
    rw [zero_mul]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hω_ne.symm)

end IsotropicLifting

section StabilizerQECC

variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I]

/-- **Existence of an abelian stabilizer lift**: given a trace-dual basis pair `hαβ` and an
isotropic `ZMod p`-subspace `S₀ ≤ symplecticTraceOrth p S₀`, there exists an abelian subgroup
`S ≤ Matrix.quditPauliGroup α β (Fin n)` of cardinality `Nat.card S₀` containing no nontrivial
scalars and realizing every `(a, b) ∈ S₀` up to a nonzero scalar phase. -/
theorem exists_abelian_stabilizer_of_isotropic {n : ℕ}
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {S₀ : Submodule (ZMod p) ((Fin n → F) × (Fin n → F))}
    (hiso : S₀ ≤ symplecticTraceOrth p S₀) :
    ∃ S : Subgroup (Matrix.quditPauliGroup α β (Fin n)),
      (∀ U ∈ S, ∀ V ∈ S, U * V = V * U) ∧
      Nat.card S = Nat.card S₀ ∧
      (∀ U ∈ S, (∃ c : ℂ,
        (U.1 : Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ) = c • 1) → U = 1) ∧
      (∀ ab ∈ S₀, ∃ U ∈ S, ∃ ζ : ℂ, ζ ≠ 0 ∧
        (U.1 : Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ) =
          ζ • Matrix.quditPauli α β ab.1 ab.2) ∧
      Module.finrank ℂ (stabilizerSubspace S) = Fintype.card F ^ n / Nat.card S₀ := by
  obtain ⟨hcomm, hcard, hscalar, hex⟩ := isotropicStabilizer_lift_props hαβ hiso
  refine ⟨isotropicStabilizer α β S₀, hcomm, hcard, hscalar, hex, ?_⟩
  rw [← hcard]
  exact (finrank_stabilizerSubspace hαβ (isotropicStabilizer α β S₀) hscalar).2

/-- **Stabilizer QECC theorem**: the stabilizer subspace of `isotropicStabilizer α β S₀` is an
`[[n, k, d]]_q` QECC whenever `Fintype.card F ^ n / Nat.card S₀ = Fintype.card F ^ k` and every
`(a, b) ∈ symplecticTraceOrth p S₀ \ S₀` has symplectic weight at least `d`. -/
theorem isQECC_stabilizerSubspace_of_card_eq [DecidableEq F] {n k d : ℕ}
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {S₀ : Submodule (ZMod p) ((Fin n → F) × (Fin n → F))}
    (hiso : S₀ ≤ symplecticTraceOrth p S₀)
    (hcard : Fintype.card F ^ n / Nat.card S₀ = Fintype.card F ^ k)
    (hdist : ∀ a b : Fin n → F,
      (a, b) ∈ symplecticTraceOrth p S₀ → (a, b) ∉ S₀ → d ≤ symplecticWeight a b) :
    IsQECC α β (stabilizerSubspace (isotropicStabilizer α β S₀)) k d := by
  obtain ⟨_, hS_card, hscalar, hex⟩ := isotropicStabilizer_lift_props hαβ hiso
  rw [isQECC_def]
  refine ⟨?_, stabilizer_knillLaflamme hαβ hex hdist⟩
  rw [(finrank_stabilizerSubspace hαβ _ hscalar).2, hS_card, hcard]

/-- **Pure stabilizer QECC theorem**: the stabilizer subspace of `isotropicStabilizer α β S₀` is a
pure `[[n, k, d]]_q` QECC whenever `Fintype.card F ^ n / Nat.card S₀ = Fintype.card F ^ k` and
every nonzero `(a, b) ∈ symplecticTraceOrth p S₀` has symplectic weight at least `d`. -/
theorem isPureQECC_stabilizerSubspace_of_card_eq [DecidableEq F] {n k d : ℕ}
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {S₀ : Submodule (ZMod p) ((Fin n → F) × (Fin n → F))}
    (hiso : S₀ ≤ symplecticTraceOrth p S₀)
    (hcard : Fintype.card F ^ n / Nat.card S₀ = Fintype.card F ^ k)
    (hdist : ∀ a b : Fin n → F,
      (a, b) ∈ symplecticTraceOrth p S₀ → (a, b) ≠ 0 → d ≤ symplecticWeight a b) :
    IsPureQECC α β (stabilizerSubspace (isotropicStabilizer α β S₀)) k d := by
  obtain ⟨_, hS_card, hscalar, hex⟩ := isotropicStabilizer_lift_props hαβ hiso
  have hdist' : ∀ a b : Fin n → F,
      (a, b) ∈ symplecticTraceOrth p S₀ → (a, b) ∉ S₀ → d ≤ symplecticWeight a b :=
    fun a b horth hnot ↦ hdist a b horth (fun h0 ↦ hnot (h0 ▸ S₀.zero_mem))
  rw [isPureQECC_def]
  refine ⟨isQECC_stabilizerSubspace_of_card_eq hαβ hiso hcard hdist',
    fun a b hpos hw u hu v hv ↦ ?_⟩
  have hnotS₀ : (a, b) ∉ S₀ := fun hmem ↦ by
    have hne : (a, b) ≠ 0 := by
      intro h0
      rw [Prod.ext_iff] at h0
      rcases (symplecticWeight_pos_iff a b).mp hpos with ha | hb
      · exact ha h0.1
      · exact hb h0.2
    exact Nat.not_le_of_lt hw (hdist a b (hiso hmem) hne)
  have hnot : (a, b) ∉ symplecticTraceOrth p S₀ := fun horth ↦
    Nat.not_le_of_lt hw (hdist' a b horth hnotS₀)
  rw [mem_symplecticTraceOrth_iff, not_forall] at hnot
  obtain ⟨cd, hcd⟩ := hnot
  rw [not_imp] at hcd
  obtain ⟨hcdS₀, hneq⟩ := hcd
  have hneq' : Matrix.quditSymplecticTrace p a cd.2 ≠ Matrix.quditSymplecticTrace p cd.1 b :=
    hneq
  obtain ⟨U, hU, w, _, hUmat⟩ := hex cd hcdS₀
  let E := Matrix.quditPauli α β a b
  let ω := WeylHeisenberg.rootOfUnity
    (Matrix.quditSymplecticTrace p a cd.2 - Matrix.quditSymplecticTrace p cd.1 b)
  have hω_ne : ω ≠ 1 := by
    rw [ne_eq, WeylHeisenberg.rootOfUnity_eq_one_iff, sub_eq_zero]
    exact hneq'
  have hconj : pMat U * E * (pMat U)ᴴ = ω • E := by
    have hcommE : pMat U * E = ω • (E * pMat U) := by
      change (U.1 : Matrix _ _ ℂ) * E = ω • (E * (U.1 : Matrix _ _ ℂ))
      rw [hUmat, smul_mul_assoc, Matrix.quditPauli_mul_comm hαβ cd.1 cd.2 a b,
        smul_comm w ω, ← mul_smul_comm]
    rw [hcommE, smul_mul_assoc, Matrix.mul_assoc, pMat_mul_conjTranspose, Matrix.mul_one]
  have hUinv : U⁻¹ ∈ isotropicStabilizer α β S₀ := (isotropicStabilizer α β S₀).inv_mem hU
  have hu' : (pMat U)ᴴ.toEuclideanLin u = u := by
    rw [← pMat_inv U]
    exact (mem_stabilizerSubspace_iff _ u).mp hu U⁻¹ hUinv
  have hv' : (pMat U)ᴴ.toEuclideanLin v = v := by
    rw [← pMat_inv U]
    exact (mem_stabilizerSubspace_iff _ v).mp hv U⁻¹ hUinv
  have hinner : ⟪u, E.toEuclideanLin v⟫_ℂ = ω * ⟪u, E.toEuclideanLin v⟫_ℂ := by
    calc ⟪u, E.toEuclideanLin v⟫_ℂ
        = ⟪(pMat U)ᴴ.toEuclideanLin u,
            E.toEuclideanLin ((pMat U)ᴴ.toEuclideanLin v)⟫_ℂ := by rw [hu', hv']
      _ = ⟪(pMat U).toEuclideanLin.adjoint u,
            E.toEuclideanLin ((pMat U)ᴴ.toEuclideanLin v)⟫_ℂ := by
          rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      _ = ⟪u, (pMat U).toEuclideanLin
            (E.toEuclideanLin ((pMat U)ᴴ.toEuclideanLin v))⟫_ℂ := by
          rw [LinearMap.adjoint_inner_left]
      _ = ⟪u, (pMat U * E * (pMat U)ᴴ).toEuclideanLin v⟫_ℂ := by
          simp only [toEuclideanLin_mul]
      _ = ⟪u, (ω • E).toEuclideanLin v⟫_ℂ := by rw [hconj]
      _ = ω * ⟪u, E.toEuclideanLin v⟫_ℂ := by
          rw [map_smul, LinearMap.smul_apply, inner_smul_right]
  have hzero : (1 - ω) * ⟪u, E.toEuclideanLin v⟫_ℂ = 0 := by linear_combination hinner
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hω_ne.symm)

/-- A stabilizer code `isotropicStabilizer α β S₀` is **impure** whenever `S₀` contains a nonzero
element of symplectic weight strictly below `d`. -/
theorem not_isPureQECC_stabilizerSubspace_of_exists_mem [DecidableEq F] {n k d : ℕ}
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {S₀ : Submodule (ZMod p) ((Fin n → F) × (Fin n → F))}
    (hiso : S₀ ≤ symplecticTraceOrth p S₀)
    (hw : ∃ ab ∈ S₀, 0 < symplecticWeight ab.1 ab.2 ∧ symplecticWeight ab.1 ab.2 < d) :
    ¬ IsPureQECC α β (stabilizerSubspace (isotropicStabilizer α β S₀)) k d := by
  intro hpure
  rw [isPureQECC_def, isQECC_def] at hpure
  obtain ⟨ab, habS₀, hpos, hlt⟩ := hw
  obtain ⟨_, _, _, hex⟩ := isotropicStabilizer_lift_props hαβ hiso
  obtain ⟨U, hU, ζ, hζ, hUmat⟩ := hex ab habS₀
  have hdim_pos : 0 < Module.finrank ℂ (stabilizerSubspace (isotropicStabilizer α β S₀)) := by
    rw [hpure.1.1]
    exact pow_pos Fintype.card_pos k
  have hnt : Nontrivial (stabilizerSubspace (isotropicStabilizer α β S₀)) :=
    Module.nontrivial_of_finrank_pos hdim_pos
  obtain ⟨⟨u, hu⟩, hune⟩ := exists_ne (0 : stabilizerSubspace (isotropicStabilizer α β S₀))
  have hune' : u ≠ 0 := fun h ↦ hune (Subtype.ext h)
  have huU : (U.1 : Matrix _ _ ℂ).toEuclideanLin u = u :=
    (mem_stabilizerSubspace_iff _ u).mp hu U hU
  have hEu : (Matrix.quditPauli α β ab.1 ab.2).toEuclideanLin u = ζ⁻¹ • u := by
    calc (Matrix.quditPauli α β ab.1 ab.2).toEuclideanLin u
        = (ζ⁻¹ • (ζ • Matrix.quditPauli α β ab.1 ab.2)).toEuclideanLin u := by
          rw [smul_smul, inv_mul_cancel₀ hζ, one_smul]
      _ = (ζ⁻¹ • (U.1 : Matrix _ _ ℂ)).toEuclideanLin u := by rw [← hUmat]
      _ = ζ⁻¹ • (U.1 : Matrix _ _ ℂ).toEuclideanLin u := by rw [map_smul, LinearMap.smul_apply]
      _ = ζ⁻¹ • u := by rw [huU]
  have h0 := hpure.2 ab.1 ab.2 hpos hlt u hu u hu
  rw [hEu, inner_smul_right, inner_self_eq_norm_sq_to_K] at h0
  rcases mul_eq_zero.mp h0 with hinv | hnorm
  · exact inv_ne_zero hζ hinv
  · have hnorm0 : (‖u‖ : ℂ) = 0 := sq_eq_zero_iff.mp hnorm
    exact hune' (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp hnorm0))

end StabilizerQECC

end PaperLib.QuantumCoding
