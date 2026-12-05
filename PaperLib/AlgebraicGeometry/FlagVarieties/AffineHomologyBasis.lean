module

public import PaperLib.AlgebraicGeometry.QuantumFlag.NilHeckeBraid
public import PaperLib.AlgebraicGeometry.QuantumFlag.QuantumModule

/-!
# Affine Grassmannian Homology Basis, Pontryagin Subalgebra Closure, and Peterson Descent

Let `P : RootPairing ι R M N` be a finite reduced crystallographic irreducible root pairing over an
Archimedean linearly ordered field `R` with simple base `b : P.Base`, and let `Λ ⊆ M` be a free
`R₀`-submodule satisfying `RootPairing.AffineNilHecke.IsWeightLattice R₀ P Λ`. Write
`S = SymmetricAlgebra R₀ Λ` and `K = FractionRing S`. Building on `NilHeckeBraid` and
`QuantumModule`, this module develops under standard Lean axioms:

1. **Bruhat unitriangularity and bases**: support length bounds on `GrassmannianCosetRep P b`,
   nonvanishing diagonal localization coefficients, the `K`-basis `affineSchubertBasisK` of
   `K[Q^∨]`, and the integral `S`-basis `affineSchubertBasisS` of `affineGrassmannianHomology`.
2. **Nil-Hecke stability and fixed-point integrality**: the simple generator action
   `nilHeckeGen_smul_affineSchubertClass` (reusing `nilHeckeGen_some_smul_etaZero` from `NilHecke`),
   `nilHeckeSubring`-stability of `H^T_int(Gr)`, and fixed-point integrality `η_μ ∈ H^T_int(Gr)`.
3. **Pontryagin subalgebra closure (under standard Lean axioms)**: linear-reflection nil-Hecke
   operators
   `affineLinearNilHeckeGen ∈ nilHeckeSubring` (via `TauCeti.exists_mem_support_weylGroupToPerm_eq`
   at `none`), the Leibniz–Pontryagin identity `nilHeckeGen_smul_mul_eq`, suffix closure
   `isGrassmannianCosetRep_of_cons_isReduced`, inductive product closure, and the Pontryagin
   `S`-subalgebra `affineGrassmannianSubalgebra` with basis `affineSchubertSubalgBasisS` and
   fixed-point elements `etaFixedPointSubalg`.
4. **Localization-to-integral descent and general parabolic Peterson map**: injectivity of
   `Algebra.TensorProduct.includeRight` on free `S`-algebras and `b.LocalizedQuantumModule S J`,
   descent `algHomOfLocalizedEval`, the general parabolic Peterson `S`-linear map
   `petersonLinearMap`, and the concrete rational `A₂` witness `a2_affineHomologyBasis_witness`.

## Main declarations

- `GrassmannianCosetRep`, `length_le_of_coeff_affineSchubertClass_ne_zero`,
  `length_lt_of_coeff_affineSchubertClass_ne_zero`,
  `coeff_affineSchubertClass_apply_zero_eq_prod`, `coeff_affineSchubertClass_apply_zero_ne_zero`.
- `affineSchubertLinearIndepK`, `affineSchubertSpanK`, `affineSchubertBasisK`,
  `affineSchubertLinearIndepS`, `affineSchubertBasisS`.
- `affineSchubertClass_eq_zero_of_not_isGrassmannianCosetRep`,
  `nilHeckeGen_smul_affineSchubertClass`, `nilHeckeSubring_smul_mem_affineGrassmannianHomology`,
  `etaFixedPoint_mem_affineGrassmannianHomology`.
- `affineLinearNilHeckeGen`, `affineLinearNilHeckeGen_mem_nilHeckeSubring`,
  `nilHeckeGen_smul_mul_eq`, `isGrassmannianCosetRep_of_cons_isReduced`,
  `affineSchubertClass_mul_mem_affineGrassmannianHomology`, `mul_mem_affineGrassmannianHomology`,
  `affineGrassmannianSubalgebra`, `affineSchubertSubalgBasisS`, `etaFixedPointSubalg`.
- `includeRight_injective_of_free`, `localizedQuantumBasisS`, `moduleFree_localizedQuantumModule`,
  `tensor_eq_sum_of_basis`, `tensor_eq_sum_of_localizedQuantum_coeff`,
  `eval_etaFixedPointSubalg_of_localized`, `map_one_of_localized`, `map_mul_of_localized`,
  `algHomOfLocalizedEval`.
- `petersonLinearMap`, `petersonLinearMap_affineSchubertClass_of_isParabolicAffine`,
  `petersonLinearMap_affineSchubertClass_of_not_isParabolicAffine`,
  `petersonLinearMap_empty_affineSchubertClass`, `petersonLinearMap_one`,
  `a2_affineHomologyBasis_witness`.
-/

public section

namespace RootPairing.AffineNilHecke

open Function Set Submodule CoxeterSystem TauCeti RootPairing.AffineCoxeter
open scoped TensorProduct

/-! ### 1. Grassmannian coset representatives and subword length bounds -/

section GrassmannianType

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base) [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

/-- Subtype of Grassmannian minimal coset representatives `W_af⁻` in `P.affineWeylGroup`. -/
abbrev GrassmannianCosetRep : Type _ :=
  {u : P.affineWeylGroup // IsGrassmannianCosetRep P b u}

theorem grassmannianCosetRepEquivCorootSpan_eq_smul_zero (u : GrassmannianCosetRep P b) :
    grassmannianCosetRepEquivCorootSpan P b u = u.1 • (0 : P.corootSpan ℤ) :=
  Subtype.ext <| by
    rw [grassmannianCosetRepEquivCorootSpan_apply, coe_affineWeylGroup_smul_corootSpan,
      Submodule.coe_zero]

theorem grassmannianCosetRepEquivCorootSpan_symm_smul_zero (μ : P.corootSpan ℤ) :
    ((grassmannianCosetRepEquivCorootSpan P b).symm μ).1 • (0 : P.corootSpan ℤ) = μ := by
  rw [← grassmannianCosetRepEquivCorootSpan_eq_smul_zero, Equiv.apply_symm_apply]

/-- The simple affine reflection `s₀ = affineSimpleRefl P b none` is always a Grassmannian minimal
coset representative. -/
theorem isGrassmannianCosetRep_affineSimpleRefl_none :
    IsGrassmannianCosetRep P b (affineSimpleRefl P b none) := by
  rw [isGrassmannianCosetRep_iff, CoxeterSystem.isMinimalCosetRep_iff, finiteSimpleSet_def]
  rintro _ ⟨i, rfl⟩ hdesc; rw [← affineCoxeterSystem_simple] at hdesc
  have hlen := (affineCoxeterSystem P b).isRightDescent_iff.mp hdesc
  rw [(affineCoxeterSystem P b).length_simple] at hlen
  have h0 := (affineCoxeterSystem P b).length_eq_zero_iff.mp (by omega :
    (affineCoxeterSystem P b).length
      ((affineCoxeterSystem P b).simple none * (affineCoxeterSystem P b).simple (some i)) = 0)
  have heq : (affineCoxeterSystem P b).simple none = (affineCoxeterSystem P b).simple (some i) := by
    calc (affineCoxeterSystem P b).simple none
        = _ * (affineCoxeterSystem P b).simple (some i) *
            (affineCoxeterSystem P b).simple (some i) := by
          rw [mul_assoc, (affineCoxeterSystem P b).simple_mul_simple_self, mul_one]
      _ = _ := by rw [h0, one_mul]
  exact Option.some_ne_none i ((affineCoxeterSystem P b).simple_injective heq).symm

/-- **Suffix closure of Grassmannian minimal coset representatives**: removing the leading letter
of a reduced word for `u ∈ W_af⁻` yields a Grassmannian minimal coset representative. -/
theorem isGrassmannianCosetRep_of_cons_isReduced {a : Option b.support}
    {ω' : List (Option b.support)}
    (hω : (affineCoxeterSystem P b).IsReduced (a :: ω'))
    (hu : IsGrassmannianCosetRep P b ((affineCoxeterSystem P b).wordProd (a :: ω'))) :
    IsGrassmannianCosetRep P b ((affineCoxeterSystem P b).wordProd ω') := by
  let cs := affineCoxeterSystem P b
  have hmul : cs.simple a * cs.wordProd (a :: ω') = cs.wordProd ω' := by
    rw [cs.wordProd_cons, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
  have hdesc : cs.IsLeftDescent (cs.wordProd (a :: ω')) a := by
    rw [CoxeterSystem.IsLeftDescent, hmul, hω.eq, List.length_cons]
    exact Nat.lt_succ_of_le (cs.length_wordProd_le ω')
  rw [isGrassmannianCosetRep_iff] at hu ⊢; rw [← hmul]
  exact hu.simple_mul_of_isLeftDescent cs hdesc

private lemma affineSubwordProd_all_true (ω : List (Option b.support)) :
    affineSubwordProd P b ω (fun _ ↦ true) = (affineCoxeterSystem P b).wordProd ω := by
  induction ω with
  | nil => simp [affineSubwordProd_nil, CoxeterSystem.wordProd_nil]
  | cons a ω ih =>
    simp [affineSubwordProd_cons, CoxeterSystem.wordProd_cons, affineCoxeterSystem_simple, ih]

private lemma length_affineSubwordProd_le (ω : List (Option b.support))
    (ε : Fin ω.length → Bool) :
    (affineCoxeterSystem P b).length (affineSubwordProd P b ω ε) ≤ ω.length := by
  induction ω with
  | nil => simp [affineSubwordProd_nil]
  | cons a ω ih =>
    rw [affineSubwordProd_cons]; conv_rhs => rw [List.length_cons]
    have htail := ih (fun k ↦ ε k.succ)
    cases h0 : ε 0
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; omega
    · simp only [↓reduceIte, ← affineCoxeterSystem_simple]
      rcases (affineCoxeterSystem P b).length_simple_mul
        (affineSubwordProd P b ω (fun k ↦ ε k.succ)) a with h | h <;> omega

private lemma length_affineSubwordProd_lt_of_ne_true (ω : List (Option b.support))
    {ε : Fin ω.length → Bool} (hε : ε ≠ fun _ ↦ true) :
    (affineCoxeterSystem P b).length (affineSubwordProd P b ω ε) < ω.length := by
  induction ω with
  | nil => exact (hε (funext fun k ↦ Fin.elim0 k)).elim
  | cons a ω ih =>
    rw [affineSubwordProd_cons]; conv_rhs => rw [List.length_cons]
    cases h0 : ε 0
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      exact Nat.lt_succ_of_le (length_affineSubwordProd_le P b ω (fun k ↦ ε k.succ))
    · simp only [↓reduceIte, ← affineCoxeterSystem_simple]
      have hne : (fun k : Fin ω.length ↦ ε k.succ) ≠ fun _ ↦ true := fun h ↦
        hε (funext fun k ↦ Fin.cases h0 (fun j ↦ congrFun h j) k)
      have htail := ih hne
      rcases (affineCoxeterSystem P b).length_simple_mul
        (affineSubwordProd P b ω (fun k ↦ ε k.succ)) a with h | h <;> omega

end GrassmannianType

/-! ### 2. Tensor-product basis descent and free localized quantum modules -/

section SymmetricAlgebraTensor

variable (R₀ : Type*) {M : Type*} [CommRing R₀]
  [AddCommGroup M] [Module R₀ M] (Λ : Submodule R₀ M)

/-- For any `S`-module `B` with `S`-basis `e` (`S = SymmetricAlgebra R₀ Λ`, `K = FractionRing S`),
a tensor identity `(1 : K) ⊗ₜ[S] x = ∑ c_μ ⊗ₜ b_μ` in `K ⊗[S] B` holds whenever it holds in every
basis coordinate after applying `algebraMap S K`. -/
theorem tensor_eq_sum_of_basis {G ιB B : Type*} [AddCommGroup B]
    [Module (SymmetricAlgebra R₀ Λ) B]
    (e : Module.Basis ιB (SymmetricAlgebra R₀ Λ) B)
    (x : B)
    (f : AddMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) G)
    (b_map : G → B)
    (hcoeff : ∀ i : ιB,
      algebraMap (SymmetricAlgebra R₀ Λ) (FractionRing (SymmetricAlgebra R₀ Λ)) (e.repr x i) =
        ∑ μ ∈ f.coeff.support, f.coeff μ *
          algebraMap (SymmetricAlgebra R₀ Λ) (FractionRing (SymmetricAlgebra R₀ Λ))
            (e.repr (b_map μ) i)) :
    (1 : FractionRing (SymmetricAlgebra R₀ Λ)) ⊗ₜ[SymmetricAlgebra R₀ Λ] x =
      ∑ μ ∈ f.coeff.support, f.coeff μ ⊗ₜ[SymmetricAlgebra R₀ Λ] b_map μ := by
  classical
  let S := SymmetricAlgebra R₀ Λ; let K := FractionRing S
  let Φ : K ⊗[S] B ≃ₗ[S] (ιB →₀ K) :=
    (TensorProduct.congr (LinearEquiv.refl S K) e.repr).trans
      (TensorProduct.finsuppScalarRight S S K ιB)
  apply Φ.injective; ext i
  have hΦ : ∀ (k : K) (y : B), Φ (k ⊗ₜ[S] y) i = k * algebraMap S K (e.repr y i) := fun k y ↦ by
    dsimp only [Φ]
    rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      TensorProduct.finsuppScalarRight_apply_tmul_apply, Algebra.smul_def, mul_comm]
  rw [hΦ 1 x, one_mul, map_sum]
  conv_rhs => rw [← Finsupp.lapply_apply (R := S) i, map_sum]
  exact (hcoeff i).trans (Finset.sum_congr rfl fun μ _ ↦ by
    rw [Finsupp.lapply_apply, hΦ (f.coeff μ) (b_map μ)])

/-- For any free commutative `S`-algebra `B` (`S = SymmetricAlgebra R₀ Λ`), the scalar extension
map `B →ₐ[S] K ⊗[S] B` (`Algebra.TensorProduct.includeRight`) is injective. -/
theorem includeRight_injective_of_free {B : Type*} [CommRing B]
    [Algebra (SymmetricAlgebra R₀ Λ) B] [Module.Free (SymmetricAlgebra R₀ Λ) B] :
    Injective (Algebra.TensorProduct.includeRight
      (R := SymmetricAlgebra R₀ Λ) (A := FractionRing (SymmetricAlgebra R₀ Λ)) (B := B)) := by
  classical
  let S := SymmetricAlgebra R₀ Λ; let K := FractionRing S
  let e := Module.Free.chooseBasis S B
  let Φ : K ⊗[S] B ≃ₗ[S] (Module.Free.ChooseBasisIndex S B →₀ K) :=
    (TensorProduct.congr (LinearEquiv.refl S K) e.repr).trans
      (TensorProduct.finsuppScalarRight S S K _)
  intro x y hxy; apply e.repr.injective; ext i
  have hΦ : ∀ z : B, Φ ((1 : K) ⊗ₜ[S] z) i = algebraMap S K (e.repr z i) := fun z ↦ by
    dsimp only [Φ]
    rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      TensorProduct.finsuppScalarRight_apply_tmul_apply, Algebra.smul_def, mul_one]
  apply IsFractionRing.injective S K
  rw [← hΦ x, ← hΦ y]; exact congrArg (fun t ↦ Φ t i) hxy

end SymmetricAlgebraTensor

section LocalizedQuantumBasis

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- Canonical `S`-basis of `b.LocalizedQuantumModule S J` indexed by
`b.ParabolicCosetRep J × b.CorootQuotient J`, identifying `y` with `(v, β) ↦ (y v).coeff β`. -/
noncomputable def localizedQuantumBasisS (S : Type*) [CommRing S] (J : Set b.support) :
    Module.Basis (b.ParabolicCosetRep J × b.CorootQuotient J) S (b.LocalizedQuantumModule S J) :=
  Module.Basis.ofRepr
    ((Finsupp.mapRange.linearEquiv (AddMonoidAlgebra.coeffLinearEquiv S)).trans
      (Finsupp.curryLinearEquiv S).symm)

@[simp, grind =] theorem localizedQuantumBasisS_repr_apply (S : Type*) [CommRing S]
    (J : Set b.support) (y : b.LocalizedQuantumModule S J)
    (v : b.ParabolicCosetRep J) (β : b.CorootQuotient J) :
    (localizedQuantumBasisS P b S J).repr y (v, β) = (y v).coeff β := (rfl)

/-- `b.LocalizedQuantumModule S J` is a free `S`-module for every commutative ring `S` and
parabolic subset `J : Set b.support`. -/
theorem moduleFree_localizedQuantumModule (S : Type*) [CommRing S] (J : Set b.support) :
    Module.Free S (b.LocalizedQuantumModule S J) :=
  Module.Free.of_basis (localizedQuantumBasisS P b S J)

/-- Coordinate criterion for localized tensor identities in
`K ⊗[S] b.LocalizedQuantumModule S J`. -/
theorem tensor_eq_sum_of_localizedQuantum_coeff (R₀ : Type*) [CommRing R₀]
    [Module R₀ M] (Λ : Submodule R₀ M) (J : Set b.support)
    (x : b.LocalizedQuantumModule (SymmetricAlgebra R₀ Λ) J)
    (f : AddMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) (P.corootSpan ℤ))
    (b_map : P.corootSpan ℤ → b.LocalizedQuantumModule (SymmetricAlgebra R₀ Λ) J)
    (hcoeff : ∀ (v : b.ParabolicCosetRep J) (β : b.CorootQuotient J),
      algebraMap (SymmetricAlgebra R₀ Λ) (FractionRing (SymmetricAlgebra R₀ Λ)) ((x v).coeff β) =
        ∑ μ ∈ f.coeff.support, f.coeff μ *
          algebraMap (SymmetricAlgebra R₀ Λ) (FractionRing (SymmetricAlgebra R₀ Λ))
            ((b_map μ v).coeff β)) :
    (1 : FractionRing (SymmetricAlgebra R₀ Λ)) ⊗ₜ[SymmetricAlgebra R₀ Λ] x =
      ∑ μ ∈ f.coeff.support, f.coeff μ ⊗ₜ[SymmetricAlgebra R₀ Λ] b_map μ :=
  tensor_eq_sum_of_basis R₀ Λ (localizedQuantumBasisS P b (SymmetricAlgebra R₀ Λ) J) x f b_map
    fun ⟨v, β⟩ ↦ hcoeff v β

end LocalizedQuantumBasis

/-! ### 3. Level-zero operator helpers and Leibniz–Pontryagin identity -/

section HomologyHelpers

variable (R₀ : Type*) {ι R M N : Type*} [CommRing R₀] [IsDomain R₀]
  [Field R] [Algebra R₀ R]
  [AddCommGroup M] [Module R M] [Module R₀ M] [IsScalarTower R₀ R M]
  [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (Λ : Submodule R₀ M) [Module.Free R₀ Λ] [IsWeightLattice R₀ P Λ]

private noncomputable def homologyCoeffLinearMap (μ : P.corootSpan ℤ) :
    AddMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) (P.corootSpan ℤ) →ₗ[
      FractionRing (SymmetricAlgebra R₀ Λ)] FractionRing (SymmetricAlgebra R₀ Λ) :=
  (Finsupp.lapply μ).comp (AddMonoidAlgebra.coeffLinearEquiv _).toLinearMap

omit [IsDomain R₀] [Algebra R₀ R] [IsScalarTower R₀ R M] [Module.Free R₀ Λ]
  [IsWeightLattice R₀ P Λ] in
private lemma homologyCoeffLinearMap_apply (μ : P.corootSpan ℤ)
    (x : AddMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) (P.corootSpan ℤ)) :
    homologyCoeffLinearMap R₀ P Λ μ x = x.coeff μ := (rfl)

private lemma skewSingle_one_smul_homology (c : FractionRing (SymmetricAlgebra R₀ Λ))
    (y : AddMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) (P.corootSpan ℤ)) :
    (SkewMonoidAlgebra.single (1 : P.affineWeylGroup) c :
      SkewMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) P.affineWeylGroup) • y = c • y := by
  rw [← nilHeckeActHom_apply, nilHeckeActHom_single, map_one, mul_one]; rfl

private lemma weylToAffine_smul_rootFrac (w : P.weylGroup) (j : ι) :
    P.weylToAffine w • rootFrac R₀ P Λ j = rootFrac R₀ P Λ (P.weylGroupToPerm w j) := by
  rw [rootFrac_def, rootFrac_def, affineWeylGroup_smul_algebraMap_symm, rootSym_def, rootSym_def,
    affineWeylGroup_smul_ι, affineLinearProj_weylToAffine]
  congr 2; apply Subtype.ext
  rw [coe_weylWeightLatticeEquiv_apply, coe_weightRoot, coe_weightRoot, P.weylGroup_apply_root]

private lemma affineWeylGroup_smul_eq_of_affineLinearProj_eq {g₁ g₂ : P.affineWeylGroup}
    (h : affineLinearProj P g₁ = affineLinearProj P g₂)
    (q : FractionRing (SymmetricAlgebra R₀ Λ)) : g₁ • q = g₂ • q := by
  have hhom :
      MulSemiringAction.toRingHom P.affineWeylGroup
          (FractionRing (SymmetricAlgebra R₀ Λ)) g₁ =
        MulSemiringAction.toRingHom P.affineWeylGroup
          (FractionRing (SymmetricAlgebra R₀ Λ)) g₂ := by
    refine IsFractionRing.ringHom_ext (A := SymmetricAlgebra R₀ Λ) fun f ↦ ?_
    change g₁ • algebraMap (SymmetricAlgebra R₀ Λ)
        (FractionRing (SymmetricAlgebra R₀ Λ)) f =
      g₂ • algebraMap (SymmetricAlgebra R₀ Λ)
        (FractionRing (SymmetricAlgebra R₀ Λ)) f
    rw [affineWeylGroup_smul_algebraMap_symm, affineWeylGroup_smul_algebraMap_symm,
      affineWeylGroup_smul_eq_map, affineWeylGroup_smul_eq_map, h]
  exact DFunLike.congr_fun hhom q

private noncomputable def localizedEvalAlgHom {B : Type*} [CommRing B]
    [Algebra (SymmetricAlgebra R₀ Λ) B]
    (b_map : P.corootSpan ℤ → B)
    (hb0 : b_map 0 = 1) (hbmul : ∀ μ₁ μ₂, b_map (μ₁ + μ₂) = b_map μ₁ * b_map μ₂) :
    AddMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) (P.corootSpan ℤ) →ₐ[
      FractionRing (SymmetricAlgebra R₀ Λ)]
      FractionRing (SymmetricAlgebra R₀ Λ) ⊗[SymmetricAlgebra R₀ Λ] B :=
  AddMonoidAlgebra.lift (FractionRing (SymmetricAlgebra R₀ Λ))
    (FractionRing (SymmetricAlgebra R₀ Λ) ⊗[SymmetricAlgebra R₀ Λ] B) (P.corootSpan ℤ)
    { toFun := fun m ↦ (1 : FractionRing (SymmetricAlgebra R₀ Λ)) ⊗ₜ[SymmetricAlgebra R₀ Λ]
        b_map (Multiplicative.toAdd m)
      map_one' := by
        change (1 : FractionRing (SymmetricAlgebra R₀ Λ)) ⊗ₜ[SymmetricAlgebra R₀ Λ] b_map 0 = 1
        rw [hb0, Algebra.TensorProduct.one_def]
      map_mul' := fun m₁ m₂ ↦ by
        change (1 : FractionRing (SymmetricAlgebra R₀ Λ)) ⊗ₜ[SymmetricAlgebra R₀ Λ]
            b_map (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂) = _
        rw [hbmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul] }

omit [IsDomain R₀] [Algebra R₀ R] [IsScalarTower R₀ R M] [Module.Free R₀ Λ]
  [IsWeightLattice R₀ P Λ] in
private lemma localizedEvalAlgHom_single {B : Type*} [CommRing B]
    [Algebra (SymmetricAlgebra R₀ Λ) B] (b_map : P.corootSpan ℤ → B)
    (hb0 : b_map 0 = 1) (hbmul : ∀ μ₁ μ₂, b_map (μ₁ + μ₂) = b_map μ₁ * b_map μ₂)
    (μ : P.corootSpan ℤ) (c : FractionRing (SymmetricAlgebra R₀ Λ)) :
    localizedEvalAlgHom R₀ P Λ b_map hb0 hbmul (AddMonoidAlgebra.single μ c) =
      c ⊗ₜ[SymmetricAlgebra R₀ Λ] b_map μ := by
  rw [localizedEvalAlgHom, AddMonoidAlgebra.lift_single]
  change c • ((1 : FractionRing (SymmetricAlgebra R₀ Λ)) ⊗ₜ[SymmetricAlgebra R₀ Λ] b_map μ) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

omit [IsDomain R₀] [Algebra R₀ R] [IsScalarTower R₀ R M] [Module.Free R₀ Λ]
  [IsWeightLattice R₀ P Λ] in
private lemma localizedEvalAlgHom_apply {B : Type*} [CommRing B]
    [Algebra (SymmetricAlgebra R₀ Λ) B] (b_map : P.corootSpan ℤ → B)
    (hb0 : b_map 0 = 1) (hbmul : ∀ μ₁ μ₂, b_map (μ₁ + μ₂) = b_map μ₁ * b_map μ₂)
    (f : AddMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) (P.corootSpan ℤ)) :
    localizedEvalAlgHom R₀ P Λ b_map hb0 hbmul f =
      ∑ μ ∈ f.coeff.support, f.coeff μ ⊗ₜ[SymmetricAlgebra R₀ Λ] b_map μ := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ localizedEvalAlgHom_single R₀ P Λ b_map hb0 hbmul μ _

section AffineLinearGen

variable [Finite ι] [Nonempty ι] [LinearOrder R] [IsStrictOrderedRing R] (b : P.Base)

/-- Linear-reflection counterpart `Ā_a = β_a⁻¹ (1 - [lin(s_a)])` of `nilHeckeGen R₀ P Λ b a`. -/
noncomputable def affineLinearNilHeckeGen (a : Option b.support) :
    SkewMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) P.affineWeylGroup :=
  (rootFrac R₀ P Λ (b.affineSimpleRootIndex a))⁻¹ •
    (1 - SkewMonoidAlgebra.single
      (P.weylToAffine (affineLinearProj P (affineSimpleRefl P b a))) 1)

theorem affineLinearNilHeckeGen_def (a : Option b.support) :
    affineLinearNilHeckeGen R₀ P Λ b a =
      (rootFrac R₀ P Λ (b.affineSimpleRootIndex a))⁻¹ •
        (1 - SkewMonoidAlgebra.single
          (P.weylToAffine (affineLinearProj P (affineSimpleRefl P b a))) 1) := (rfl)

private lemma affineLinearNilHeckeGen_eq_sub (a : Option b.support) :
    affineLinearNilHeckeGen R₀ P Λ b a =
      SkewMonoidAlgebra.single 1 (rootFrac R₀ P Λ (b.affineSimpleRootIndex a))⁻¹ -
        SkewMonoidAlgebra.single
          (P.weylToAffine (affineLinearProj P (affineSimpleRefl P b a)))
          (rootFrac R₀ P Λ (b.affineSimpleRootIndex a))⁻¹ := by
  rw [affineLinearNilHeckeGen_def, smul_sub,
    show (1 : SkewMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) P.affineWeylGroup) =
      SkewMonoidAlgebra.single 1 1 from rfl,
    SkewMonoidAlgebra.smul_single, SkewMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

@[simp, grind =] theorem affineLinearNilHeckeGen_some (i : b.support) :
    affineLinearNilHeckeGen R₀ P Λ b (some i) = nilHeckeGen R₀ P Λ b (some i) := by
  rw [affineLinearNilHeckeGen_eq_sub, nilHeckeGen_def, affineLinearProj_affineSimpleRefl,
    RootPairing.Base.affineSimpleRootIndex_some, weylToAffine_ofIdx_eq_affineSimpleRefl]

omit [CommRing R₀] [IsDomain R₀] [Algebra R₀ R] [Module R₀ M] [IsScalarTower R₀ R M]
  [Module.Free R₀ Λ] [IsWeightLattice R₀ P Λ] in
private lemma affineSimpleRefl_smul_add (a : Option b.support) (μ ν : P.corootSpan ℤ) :
    affineSimpleRefl P b a • (μ + ν) =
      affineSimpleRefl P b a • μ +
        P.weylToAffine (affineLinearProj P (affineSimpleRefl P b a)) • ν := by
  apply Subtype.ext
  rw [coe_affineWeylGroup_smul_corootSpan, Submodule.coe_add, Submodule.coe_add,
    coe_affineWeylGroup_smul_corootSpan, coe_affineWeylGroup_smul_corootSpan,
    P.weylToAffine_apply, coweightAct_affineLinearProj]
  conv_lhs => rw [AffineEquiv.apply_eq_linear_add]
  conv_rhs => rw [AffineEquiv.apply_eq_linear_add]
  rw [map_add]; abel

/-- **Exact Leibniz–Pontryagin identity**: commuting `nilHeckeGen R₀ P Λ b a` past the Pontryagin
product in `K[Q^∨]` produces the linear-reflection operator `affineLinearNilHeckeGen`. -/
theorem nilHeckeGen_smul_mul_eq (a : Option b.support)
    (x y : AddMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) (P.corootSpan ℤ)) :
    (nilHeckeGen R₀ P Λ b a • x) * y =
      nilHeckeGen R₀ P Λ b a •
          (x * (SkewMonoidAlgebra.single
            (P.weylToAffine (affineLinearProj P (affineSimpleRefl P b a)))
            (1 : FractionRing (SymmetricAlgebra R₀ Λ)) • y)) +
        x * (affineLinearNilHeckeGen R₀ P Λ b a • y) := by
  let K := FractionRing (SymmetricAlgebra R₀ Λ)
  let s := affineSimpleRefl P b a
  let sBar := P.weylToAffine (affineLinearProj P s)
  let r := (rootFrac R₀ P Λ (b.affineSimpleRootIndex a))⁻¹
  have hsBar_sq : sBar * sBar = 1 := by
    dsimp only [sBar, s]
    rw [← map_mul, affineLinearProj_affineSimpleRefl, RootPairing.weylGroup.ofIdx_mul_self,
      map_one]
  have hs_sBar_q : ∀ q : K, s • (sBar • q) = q := fun q ↦ by
    rw [← mul_smul]
    have hlin : affineLinearProj P (s * sBar) = affineLinearProj P 1 := by
      rw [map_mul, map_one, affineLinearProj_weylToAffine, affineLinearProj_affineSimpleRefl,
        RootPairing.weylGroup.ofIdx_mul_self]
    rw [affineWeylGroup_smul_eq_of_affineLinearProj_eq R₀ P Λ hlin, one_smul]
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => rw [smul_add, add_mul, ih₁, ih₂, add_mul, add_mul, smul_add]; abel
  | single μ p =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ ih₁ ih₂ =>
      rw [mul_add, ih₁, ih₂, smul_add, mul_add, smul_add, smul_add, mul_add]; abel
    | single ν q =>
      have hlin_y : affineLinearNilHeckeGen R₀ P Λ b a • AddMonoidAlgebra.single ν q =
          AddMonoidAlgebra.single ν (r * q) -
            AddMonoidAlgebra.single (sBar • ν) (r * (sBar • q)) := by
        rw [affineLinearNilHeckeGen_eq_sub, sub_smul, skewSingle_smul_homologySingle,
          skewSingle_smul_homologySingle, one_smul, one_smul]
      have hshift : s • (μ + sBar • ν) = s • μ + ν := by
        rw [affineSimpleRefl_smul_add, ← mul_smul, hsBar_sq, one_smul]
      rw [nilHeckeGen_smul_homologySingle, sub_mul, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single, skewSingle_smul_homologySingle, one_mul,
        AddMonoidAlgebra.single_mul_single, nilHeckeGen_smul_homologySingle, hlin_y, mul_sub,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, hshift,
        smul_mul', hs_sBar_q]
      rw [show r * (p * (sBar • q)) = p * (r * (sBar • q)) by ring,
        show r * ((s • p) * q) = r * (s • p) * q by ring,
        show p * (r * q) = r * p * q by ring]
      abel

end AffineLinearGen

end HomologyHelpers

/-! ### 4. Bruhat unitriangularity, bases, nil-Hecke stability, closure, and descent -/

section BruhatBasisAndClosure

variable (R₀ : Type*) {ι R M N : Type*} [CommRing R₀] [IsDomain R₀]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R] [Algebra R₀ R]
  [AddCommGroup M] [Module R M] [Module R₀ M] [IsScalarTower R₀ R M]
  [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (Λ : Submodule R₀ M) [Module.Free R₀ Λ] [IsWeightLattice R₀ P Λ]
  [Finite ι] [Nonempty ι] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
  (b : P.Base)

private lemma exists_subword_apply_zero_eq_of_coeff_ne_zero {u : P.affineWeylGroup}
    {ω : List (Option b.support)} (hω : (affineCoxeterSystem P b).IsReduced ω)
    (huω : u = (affineCoxeterSystem P b).wordProd ω) {μ : P.corootSpan ℤ}
    (hμ : (affineSchubertClass R₀ P Λ b u).coeff μ ≠ 0) :
    ∃ ε : Fin ω.length → Bool, affineSubwordProd P b ω ε • (0 : P.corootSpan ℤ) = μ := by
  classical
  rw [huω, affineSchubertClass_eq_sum_subword R₀ P Λ b hω, ← homologyCoeffLinearMap_apply,
    map_sum] at hμ
  obtain ⟨ε, -, hε⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  rw [homologyCoeffLinearMap_apply, AddMonoidAlgebra.coeff_single] at hε
  refine ⟨ε, ?_⟩
  by_contra hne
  exact hε (Finsupp.single_eq_of_ne (Ne.symm hne))

/-- **Bruhat length upper bound on support of `ξ_u`**: if `(affineSchubertClass u).coeff μ ≠ 0`,
then `ℓ(u_μ) ≤ ℓ(u)` where `u_μ ∈ W_af⁻` is the unique Grassmannian representative with
`u_μ(0) = μ`. -/
theorem length_le_of_coeff_affineSchubertClass_ne_zero (u : GrassmannianCosetRep P b)
    (μ : P.corootSpan ℤ) (hμ : (affineSchubertClass R₀ P Λ b u.1).coeff μ ≠ 0) :
    (affineCoxeterSystem P b).length ((grassmannianCosetRepEquivCorootSpan P b).symm μ).1 ≤
      (affineCoxeterSystem P b).length u.1 := by
  let v := (grassmannianCosetRepEquivCorootSpan P b).symm μ
  obtain ⟨ω, hω, huω⟩ := (affineCoxeterSystem P b).exists_isReduced u.1
  obtain ⟨ε, hε⟩ := exists_subword_apply_zero_eq_of_coeff_ne_zero R₀ P Λ b hω huω hμ
  rw [← grassmannianCosetRepEquivCorootSpan_symm_smul_zero P b μ] at hε
  have hle : (affineCoxeterSystem P b).length v.1 ≤
      (affineCoxeterSystem P b).length (affineSubwordProd P b ω ε) := by
    by_contra hlt; push Not at hlt
    exact apply_zero_ne_of_length_lt_of_isGrassmannianCosetRep P b v.2 hlt
      (congrArg Subtype.val hε)
  exact hle.trans ((length_affineSubwordProd_le P b ω ε).trans (by rw [← hω.eq, ← huω]))

/-- **Strict off-diagonal length drop**: if `u, v : GrassmannianCosetRep P b` are distinct and
`(affineSchubertClass u).coeff (v • 0) ≠ 0`, then `ℓ(v) < ℓ(u)`. -/
theorem length_lt_of_coeff_affineSchubertClass_ne_zero {u v : GrassmannianCosetRep P b}
    (huv : u ≠ v) (hcoeff : (affineSchubertClass R₀ P Λ b u.1).coeff (v.1 • 0) ≠ 0) :
    (affineCoxeterSystem P b).length v.1 < (affineCoxeterSystem P b).length u.1 := by
  obtain ⟨ω, hω, huω⟩ := (affineCoxeterSystem P b).exists_isReduced u.1
  obtain ⟨ε, h0⟩ := exists_subword_apply_zero_eq_of_coeff_ne_zero R₀ P Λ b hω huω hcoeff
  have hε_ne : ε ≠ fun _ ↦ true := by
    rintro rfl
    rw [affineSubwordProd_all_true, ← huω] at h0
    apply huv; apply (grassmannianCosetRepEquivCorootSpan P b).injective
    rw [grassmannianCosetRepEquivCorootSpan_eq_smul_zero,
      grassmannianCosetRepEquivCorootSpan_eq_smul_zero, h0]
  have hle : (affineCoxeterSystem P b).length v.1 ≤
      (affineCoxeterSystem P b).length (affineSubwordProd P b ω ε) := by
    by_contra hlt; push Not at hlt
    exact apply_zero_ne_of_length_lt_of_isGrassmannianCosetRep P b v.2 hlt
      (congrArg Subtype.val h0)
  exact lt_of_le_of_lt hle
    ((length_affineSubwordProd_lt_of_ne_true P b ω hε_ne).trans_eq (by rw [← hω.eq, ← huω]))

/-- **Diagonal localization coefficient of `ξ_u`**: along any reduced word `ω` of `u ∈ W_af⁻`, the
coefficient of `η_{u(0)}` in `ξ_u` is the full subword factor product. -/
theorem coeff_affineSchubertClass_apply_zero_eq_prod (u : GrassmannianCosetRep P b)
    {ω : List (Option b.support)} (hω : (affineCoxeterSystem P b).IsReduced ω)
    (huω : (affineCoxeterSystem P b).wordProd ω = u.1) :
    (affineSchubertClass R₀ P Λ b u.1).coeff (u.1 • 0) =
      ∏ k : Fin ω.length, affineSubwordFactor R₀ P Λ b ω (fun _ ↦ true) k := by
  classical
  rw [← huω, affineSchubertClass_eq_sum_subword R₀ P Λ b hω, ← homologyCoeffLinearMap_apply,
    map_sum, Finset.sum_eq_single (fun _ : Fin ω.length ↦ true)]
  · rw [affineSubwordProd_all_true, homologyCoeffLinearMap_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same]
  · intro ε _ hε
    have hlt : (affineCoxeterSystem P b).length (affineSubwordProd P b ω ε) <
        (affineCoxeterSystem P b).length u.1 := by
      rw [← huω, hω.eq]; exact length_affineSubwordProd_lt_of_ne_true P b ω hε
    have hne : affineSubwordProd P b ω ε • (0 : P.corootSpan ℤ) ≠
        (affineCoxeterSystem P b).wordProd ω • (0 : P.corootSpan ℤ) := fun heq ↦
      apply_zero_ne_of_length_lt_of_isGrassmannianCosetRep P b u.2 hlt
        (by rw [← huω]; exact congrArg Subtype.val heq)
    rw [homologyCoeffLinearMap_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne hne.symm]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- **Nonvanishing diagonal coefficient**: for every `u : GrassmannianCosetRep P b`, the
coefficient of `η_{u(0)}` in `ξ_u` is nonzero in `FractionRing (SymmetricAlgebra R₀ Λ)`. -/
theorem coeff_affineSchubertClass_apply_zero_ne_zero (u : GrassmannianCosetRep P b) :
    (affineSchubertClass R₀ P Λ b u.1).coeff (u.1 • 0) ≠ 0 := by
  obtain ⟨ω, hω, huω⟩ := (affineCoxeterSystem P b).exists_isReduced u.1
  rw [coeff_affineSchubertClass_apply_zero_eq_prod R₀ P Λ b u hω huω.symm]
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ affineSubwordFactor_ne_zero R₀ P Λ b ω _ k

/-- The affine Schubert classes `{ξ_u}_{u ∈ W_af⁻}` are linearly independent over
`FractionRing (SymmetricAlgebra R₀ Λ)`. -/
theorem affineSchubertLinearIndepK :
    LinearIndependent (FractionRing (SymmetricAlgebra R₀ Λ))
      (fun u : GrassmannianCosetRep P b ↦ affineSchubertClass R₀ P Λ b u.1) := by
  classical
  rw [linearIndependent_iff']; intro s c hsum u₀ hu₀; by_contra hc₀
  let supp := s.filter fun u ↦ c u ≠ 0
  obtain ⟨v, hv_mem, hv_max⟩ := supp.exists_max_image
    (fun u ↦ (affineCoxeterSystem P b).length u.1) ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, hc₀⟩⟩
  obtain ⟨hv_s, hcv⟩ := Finset.mem_filter.mp hv_mem
  have hval := congrArg (homologyCoeffLinearMap R₀ P Λ (v.1 • 0)) hsum
  rw [map_zero, map_sum, Finset.sum_eq_single v] at hval
  · rw [map_smul, smul_eq_mul, homologyCoeffLinearMap_apply] at hval
    exact (mul_ne_zero hcv (coeff_affineSchubertClass_apply_zero_ne_zero R₀ P Λ b v)) hval
  · intro u hu_s huv
    by_cases hcu : c u = 0
    · simp [hcu]
    · have hle := hv_max u (Finset.mem_filter.mpr ⟨hu_s, hcu⟩)
      have hz : (affineSchubertClass R₀ P Λ b u.1).coeff (v.1 • 0) = 0 := by
        by_contra hnz
        have hlt := length_lt_of_coeff_affineSchubertClass_ne_zero R₀ P Λ b huv hnz; omega
      rw [map_smul, homologyCoeffLinearMap_apply, hz, smul_zero]
  · intro hmem; exact (hmem hv_s).elim

/-- The affine Schubert classes `{ξ_u}_{u ∈ W_af⁻}` span `K[Q^∨]` over
`FractionRing (SymmetricAlgebra R₀ Λ)`. -/
theorem affineSchubertSpanK :
    Submodule.span (FractionRing (SymmetricAlgebra R₀ Λ))
      (Set.range (fun u : GrassmannianCosetRep P b ↦ affineSchubertClass R₀ P Λ b u.1)) = ⊤ := by
  classical
  let K := FractionRing (SymmetricAlgebra R₀ Λ)
  let M := Submodule.span K
    (Set.range (fun u : GrassmannianCosetRep P b ↦ affineSchubertClass R₀ P Λ b u.1))
  have hsingle_u : ∀ n : ℕ, ∀ u : GrassmannianCosetRep P b,
      (affineCoxeterSystem P b).length u.1 = n →
      AddMonoidAlgebra.single (u.1 • (0 : P.corootSpan ℤ)) (1 : K) ∈ M := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u hu_len
      let ξ := affineSchubertClass R₀ P Λ b u.1
      have hc₀ : ξ.coeff (u.1 • 0) ≠ 0 := coeff_affineSchubertClass_apply_zero_ne_zero R₀ P Λ b u
      have hsupp : u.1 • (0 : P.corootSpan ℤ) ∈ ξ.coeff.support := Finsupp.mem_support_iff.mpr hc₀
      have hexp : ξ = ξ.coeff (u.1 • 0) • AddMonoidAlgebra.single (u.1 • 0) (1 : K) +
          ∑ μ ∈ ξ.coeff.support.erase (u.1 • 0), ξ.coeff μ • AddMonoidAlgebra.single μ (1 : K) := by
        conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single ξ, Finsupp.sum]
        rw [Finset.sum_congr rfl fun μ _ ↦ show AddMonoidAlgebra.single μ (ξ.coeff μ) =
            ξ.coeff μ • AddMonoidAlgebra.single μ (1 : K) by
              rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one],
          ← Finset.add_sum_erase _ _ hsupp]
      have htail_mem : ∑ μ ∈ ξ.coeff.support.erase (u.1 • 0),
          ξ.coeff μ • AddMonoidAlgebra.single μ (1 : K) ∈ M := by
        refine Submodule.sum_mem M fun μ hμ ↦ Submodule.smul_mem M _ ?_
        obtain ⟨hμ_ne, hμ_supp⟩ := Finset.mem_erase.mp hμ
        let v := (grassmannianCosetRepEquivCorootSpan P b).symm μ
        have hv0 := grassmannianCosetRepEquivCorootSpan_symm_smul_zero P b μ
        have huv : u ≠ v := fun h ↦ hμ_ne (hv0.symm.trans (h ▸ rfl))
        have hlt : (affineCoxeterSystem P b).length v.1 < n := hu_len ▸
          length_lt_of_coeff_affineSchubertClass_ne_zero R₀ P Λ b huv
            (by rw [hv0]; exact Finsupp.mem_support_iff.mp hμ_supp)
        rw [← hv0]; exact ih _ hlt v rfl
      have hdiag : ξ.coeff (u.1 • 0) • AddMonoidAlgebra.single (u.1 • 0) (1 : K) ∈ M := by
        rw [eq_sub_of_add_eq hexp.symm]
        exact Submodule.sub_mem M (Submodule.subset_span ⟨u, rfl⟩) htail_mem
      simpa [smul_smul, inv_mul_cancel₀ hc₀] using Submodule.smul_mem M (ξ.coeff (u.1 • 0))⁻¹ hdiag
  refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact Submodule.zero_mem M
  | add _ _ hx₁ hx₂ => exact Submodule.add_mem M hx₁ hx₂
  | single μ q =>
    rw [show AddMonoidAlgebra.single μ q = q • AddMonoidAlgebra.single μ (1 : K) by
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]]
    refine Submodule.smul_mem M q ?_
    rw [← grassmannianCosetRepEquivCorootSpan_symm_smul_zero P b μ]
    exact hsingle_u _ ((grassmannianCosetRepEquivCorootSpan P b).symm μ) rfl

/-- The affine Schubert `K`-basis `{ξ_u}_{u ∈ W_af⁻}` of `K[Q^∨]`. -/
noncomputable def affineSchubertBasisK :
    Module.Basis (GrassmannianCosetRep P b) (FractionRing (SymmetricAlgebra R₀ Λ))
      (AddMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) (P.corootSpan ℤ)) :=
  Module.Basis.mk (affineSchubertLinearIndepK R₀ P Λ b) (affineSchubertSpanK R₀ P Λ b).ge

@[simp, grind =] theorem affineSchubertBasisK_apply (u : GrassmannianCosetRep P b) :
    affineSchubertBasisK R₀ P Λ b u = affineSchubertClass R₀ P Λ b u.1 :=
  Module.Basis.mk_apply _ _ u

/-- The affine Schubert classes `{ξ_u}_{u ∈ W_af⁻}` are linearly independent over
`SymmetricAlgebra R₀ Λ`. -/
theorem affineSchubertLinearIndepS :
    LinearIndependent (SymmetricAlgebra R₀ Λ)
      (fun u : GrassmannianCosetRep P b ↦ affineSchubertClass R₀ P Λ b u.1) :=
  (affineSchubertLinearIndepK R₀ P Λ b).restrict_scalars
    (by simpa [Algebra.smul_def] using
      IsFractionRing.injective (SymmetricAlgebra R₀ Λ) (FractionRing (SymmetricAlgebra R₀ Λ)))

private lemma affineGrassmannianHomology_eq_span_range :
    affineGrassmannianHomology R₀ P Λ b =
      Submodule.span (SymmetricAlgebra R₀ Λ)
        (Set.range (fun u : GrassmannianCosetRep P b ↦ affineSchubertClass R₀ P Λ b u.1)) := by
  rw [affineGrassmannianHomology_def]; congr 1; ext x; constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩
  · rintro ⟨⟨u, hu⟩, rfl⟩; exact ⟨u, hu, rfl⟩

/-- The affine Schubert `S`-basis `{ξ_u}_{u ∈ W_af⁻}` of `affineGrassmannianHomology R₀ P Λ b`. -/
noncomputable def affineSchubertBasisS :
    Module.Basis (GrassmannianCosetRep P b) (SymmetricAlgebra R₀ Λ)
      (affineGrassmannianHomology R₀ P Λ b) :=
  (Module.Basis.span (affineSchubertLinearIndepS R₀ P Λ b)).map
    (LinearEquiv.ofEq _ _ (affineGrassmannianHomology_eq_span_range R₀ P Λ b)).symm

@[simp, grind =] theorem affineSchubertBasisS_apply (u : GrassmannianCosetRep P b) :
    affineSchubertBasisS R₀ P Λ b u =
      ⟨affineSchubertClass R₀ P Λ b u.1,
        affineSchubertClass_mem_affineGrassmannianHomology R₀ P Λ b u.2⟩ := by
  apply Subtype.ext
  change ((Module.Basis.span (affineSchubertLinearIndepS R₀ P Λ b)) u).1 = _
  rw [Module.Basis.span_apply]

theorem coe_affineSchubertBasisS_apply (u : GrassmannianCosetRep P b) :
    ((affineSchubertBasisS R₀ P Λ b u : affineGrassmannianHomology R₀ P Λ b) :
      AddMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) (P.corootSpan ℤ)) =
      affineSchubertClass R₀ P Λ b u.1 := by simp

/-- Any non-Grassmannian affine Weyl element `g ∉ W_af⁻` annihilates `etaZero`. -/
theorem affineSchubertClass_eq_zero_of_not_isGrassmannianCosetRep {g : P.affineWeylGroup}
    (hg : ¬IsGrassmannianCosetRep P b g) :
    affineSchubertClass R₀ P Λ b g = 0 := by
  rw [isGrassmannianCosetRep_iff, CoxeterSystem.isMinimalCosetRep_iff, finiteSimpleSet_def] at hg
  push Not at hg
  obtain ⟨_, ⟨i, rfl⟩, hdesc⟩ := hg
  have hlen := (affineCoxeterSystem P b).isRightDescent_iff.mp hdesc
  let g' := g * affineSimpleRefl P b (some i)
  have hg_eq : g' * affineSimpleRefl P b (some i) = g := by
    dsimp only [g']; rw [mul_assoc, affineSimpleRefl_mul_self, mul_one]
  have hlen_i : (affineCoxeterSystem P b).length (affineSimpleRefl P b (some i)) = 1 := by
    rw [← affineCoxeterSystem_simple, (affineCoxeterSystem P b).length_simple]
  have hadd : (affineCoxeterSystem P b).length g = (affineCoxeterSystem P b).length g' + 1 := by
    rw [← hlen]; dsimp only [g']; rw [← affineCoxeterSystem_simple]
  have hmul : nilHeckeElem R₀ P Λ b g =
      nilHeckeElem R₀ P Λ b g' * nilHeckeGen R₀ P Λ b (some i) := by
    rw [← nilHeckeElem_affineSimpleRefl R₀ P Λ b (some i), nilHeckeElem_mul, hg_eq, hlen_i]
    simp only [hadd, ↓reduceIte]
  rw [affineSchubertClass_def, hmul, mul_smul, nilHeckeGen_some_smul_etaZero, smul_zero]

/-- **Action of simple nil-Hecke generators on Grassmannian Schubert classes**:
`A_a • ξ_u = ξ_{s_a u}` when `a` is not a left descent of `u` and `s_a u ∈ W_af⁻`, and `0`
otherwise. -/
theorem nilHeckeGen_smul_affineSchubertClass (a : Option b.support)
    (u : GrassmannianCosetRep P b) :
    ((¬(affineCoxeterSystem P b).IsLeftDescent u.1 a ∧
        IsGrassmannianCosetRep P b (affineSimpleRefl P b a * u.1)) →
      nilHeckeGen R₀ P Λ b a • affineSchubertClass R₀ P Λ b u.1 =
        affineSchubertClass R₀ P Λ b (affineSimpleRefl P b a * u.1)) ∧
    (((affineCoxeterSystem P b).IsLeftDescent u.1 a ∨
        ¬IsGrassmannianCosetRep P b (affineSimpleRefl P b a * u.1)) →
      nilHeckeGen R₀ P Λ b a • affineSchubertClass R₀ P Λ b u.1 = 0) := by
  refine ⟨fun ⟨hnd, _⟩ ↦ ?_, fun hor ↦ ?_⟩
  · rw [affineSchubertClass_def, ← mul_smul,
      nilHeckeGen_mul_nilHeckeElem_of_not_isLeftDescent R₀ P Λ b hnd, ← affineSchubertClass_def]
  · rcases hor with hdesc | hng
    · rw [affineSchubertClass_def, ← mul_smul,
        nilHeckeGen_mul_nilHeckeElem_of_isLeftDescent R₀ P Λ b hdesc, zero_smul]
    · by_cases hdesc : (affineCoxeterSystem P b).IsLeftDescent u.1 a
      · rw [affineSchubertClass_def, ← mul_smul,
          nilHeckeGen_mul_nilHeckeElem_of_isLeftDescent R₀ P Λ b hdesc, zero_smul]
      · rw [affineSchubertClass_def, ← mul_smul,
          nilHeckeGen_mul_nilHeckeElem_of_not_isLeftDescent R₀ P Λ b hdesc,
          ← affineSchubertClass_def]
        exact affineSchubertClass_eq_zero_of_not_isGrassmannianCosetRep R₀ P Λ b hng

/-- **Nil-Hecke stability of integral affine Grassmannian homology**: `H^T_int(Gr)` is stable under
the left action of the integral nil-Hecke subring `nilHeckeSubring R₀ P Λ b`. -/
theorem nilHeckeSubring_smul_mem_affineGrassmannianHomology
    {x : SkewMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) P.affineWeylGroup}
    (hx : x ∈ nilHeckeSubring R₀ P Λ b)
    {y : AddMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) (P.corootSpan ℤ)}
    (hy : y ∈ affineGrassmannianHomology R₀ P Λ b) :
    x • y ∈ affineGrassmannianHomology R₀ P Λ b := by
  rw [nilHeckeSubring_def] at hx
  refine Subring.closure_induction (p := fun x _ ↦
      ∀ z ∈ affineGrassmannianHomology R₀ P Λ b, x • z ∈ affineGrassmannianHomology R₀ P Λ b)
    ?_ (fun _ _ ↦ by rw [zero_smul]; exact zero_mem _) (fun _ hz ↦ by rwa [one_smul])
    (fun _ _ _ _ ih₁ ih₂ z hz ↦ by rw [add_smul]; exact add_mem (ih₁ z hz) (ih₂ z hz))
    (fun _ _ ih z hz ↦ by rw [neg_smul]; exact neg_mem (ih z hz))
    (fun _ _ _ _ ih₁ ih₂ z hz ↦ by rw [mul_smul]; exact ih₁ _ (ih₂ z hz)) hx y hy
  rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩) z hz
  · rw [skewSingle_one_smul_homology, algebraMap_smul]; exact Submodule.smul_mem _ f hz
  · rw [affineGrassmannianHomology_def] at hz
    refine Submodule.span_induction (p := fun z _ ↦
        nilHeckeGen R₀ P Λ b a • z ∈ affineGrassmannianHomology R₀ P Λ b)
      ?_ (by rw [smul_zero]; exact zero_mem _)
      (fun _ _ _ _ ih₁ ih₂ ↦ by rw [smul_add]; exact add_mem ih₁ ih₂) ?_ hz
    · rintro _ ⟨u, hu, rfl⟩
      by_cases hcond : ¬(affineCoxeterSystem P b).IsLeftDescent u a ∧
          IsGrassmannianCosetRep P b (affineSimpleRefl P b a * u)
      · rw [(nilHeckeGen_smul_affineSchubertClass R₀ P Λ b a ⟨u, hu⟩).1 hcond]
        exact affineSchubertClass_mem_affineGrassmannianHomology R₀ P Λ b hcond.2
      · have hor : (affineCoxeterSystem P b).IsLeftDescent u a ∨
            ¬IsGrassmannianCosetRep P b (affineSimpleRefl P b a * u) := by
          by_cases hd : (affineCoxeterSystem P b).IsLeftDescent u a
          · exact Or.inl hd
          · exact Or.inr fun hg ↦ hcond ⟨hd, hg⟩
        rw [(nilHeckeGen_smul_affineSchubertClass R₀ P Λ b a ⟨u, hu⟩).2 hor]; exact zero_mem _
    · intro f z hz_span ih
      rw [← affineGrassmannianHomology_def] at hz_span
      have hsmul : f • z =
          (SkewMonoidAlgebra.single (1 : P.affineWeylGroup)
            (algebraMap (SymmetricAlgebra R₀ Λ) (FractionRing (SymmetricAlgebra R₀ Λ)) f) :
            SkewMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) P.affineWeylGroup) • z := by
        rw [skewSingle_one_smul_homology, algebraMap_smul]
      rw [hsmul, ← mul_smul, nilHeckeGen_mul_scalar R₀ P Λ b a f, add_smul, mul_smul,
        skewSingle_one_smul_homology, skewSingle_one_smul_homology, algebraMap_smul,
        algebraMap_smul]
      exact add_mem (Submodule.smul_mem _ _ ih) (Submodule.smul_mem _ _ hz_span)

/-- **Fixed-point integrality**: every coroot fixed-point class `η_μ = AddMonoidAlgebra.single μ 1`
belongs to `affineGrassmannianHomology R₀ P Λ b`. -/
theorem etaFixedPoint_mem_affineGrassmannianHomology (μ : P.corootSpan ℤ) :
    AddMonoidAlgebra.single μ (1 : FractionRing (SymmetricAlgebra R₀ Λ)) ∈
      affineGrassmannianHomology R₀ P Λ b := by
  have hact :
      (SkewMonoidAlgebra.single (P.corootTrans μ)
          (1 : FractionRing (SymmetricAlgebra R₀ Λ)) :
        SkewMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) P.affineWeylGroup) •
        etaZero R₀ P Λ =
      AddMonoidAlgebra.single μ (1 : FractionRing (SymmetricAlgebra R₀ Λ)) := by
    rw [skewSingle_smul_etaZero]; congr 1; apply Subtype.ext
    rw [coe_affineWeylGroup_smul_corootSpan, Submodule.coe_zero, P.corootTrans_apply, zero_add]
  rw [← hact]
  exact nilHeckeSubring_smul_mem_affineGrassmannianHomology R₀ P Λ b
    (single_mem_nilHeckeSubring R₀ P Λ b (P.corootTrans μ))
    (etaZero_mem_affineGrassmannianHomology R₀ P Λ b)

omit [CommRing R₀] [IsDomain R₀] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  [Algebra R₀ R] [Module R₀ M] [IsScalarTower R₀ R M] [Module.Free R₀ Λ] [IsWeightLattice R₀ P Λ]
  [Finite ι] [Nonempty ι] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] in
private lemma ofIdx_reflectionPerm_self (j : ι) :
    weylGroup.ofIdx P (P.reflectionPerm j j) = weylGroup.ofIdx P j := by
  refine weylGroup.ext fun x ↦ ?_
  rw [weylGroup.ofIdx_smul, Equiv.reflection_smul, weylGroup.ofIdx_smul, Equiv.reflection_smul,
    P.reflection_apply, P.reflection_apply, P.root_reflectionPerm, P.reflection_apply_self,
    P.coroot'_reflectionPerm_self, LinearMap.neg_apply, neg_smul, smul_neg, neg_neg]

/-- Every linear-reflection nil-Hecke operator `affineLinearNilHeckeGen R₀ P Λ b a` belongs to
the integral nil-Hecke subring `nilHeckeSubring R₀ P Λ b`. -/
theorem affineLinearNilHeckeGen_mem_nilHeckeSubring (a : Option b.support) :
    affineLinearNilHeckeGen R₀ P Λ b a ∈ nilHeckeSubring R₀ P Λ b := by
  rcases a with _ | i
  · obtain ⟨i, hi, w, hw⟩ := TauCeti.exists_mem_support_weylGroupToPerm_eq b b.highestRoot
    let i' : b.support := ⟨i, hi⟩
    have hconj :
        -(SkewMonoidAlgebra.single (P.weylToAffine w)
            (1 : FractionRing (SymmetricAlgebra R₀ Λ)) *
          nilHeckeGen R₀ P Λ b (some i') *
          SkewMonoidAlgebra.single (P.weylToAffine w⁻¹) 1) =
        affineLinearNilHeckeGen R₀ P Λ b none := by
      have hrt : P.weylToAffine w • (rootFrac R₀ P Λ i'.1)⁻¹ =
          (rootFrac R₀ P Λ b.highestRoot)⁻¹ := by
        rw [affineWeylGroup_smul_inv, weylToAffine_smul_rootFrac, hw]
      have hneg_rt : -(rootFrac R₀ P Λ b.highestRoot)⁻¹ =
          (rootFrac R₀ P Λ (b.affineSimpleRootIndex none))⁻¹ := by
        rw [RootPairing.Base.affineSimpleRootIndex_none, rootFrac_neg_index, inv_neg]
      have hrefl : P.weylToAffine w * affineSimpleRefl P b (some i') * P.weylToAffine w⁻¹ =
          P.weylToAffine (affineLinearProj P (affineSimpleRefl P b none)) := by
        rw [← weylToAffine_ofIdx_eq_affineSimpleRefl P b i', ← map_mul, ← map_mul,
          ← RootPairing.weylGroup.ofIdx_weylGroupToPerm_eq_conj, hw,
          affineLinearProj_affineSimpleRefl, RootPairing.Base.affineSimpleRootIndex_none,
          ofIdx_reflectionPerm_self]
      rw [nilHeckeGen_def, RootPairing.Base.affineSimpleRootIndex_some, mul_sub, sub_mul,
        SkewMonoidAlgebra.single_mul_single, SkewMonoidAlgebra.single_mul_single,
        SkewMonoidAlgebra.single_mul_single, SkewMonoidAlgebra.single_mul_single]
      simp only [mul_one, one_mul, smul_one, ← map_mul, mul_inv_cancel, map_one, hrt]
      rw [hrefl, neg_sub, affineLinearNilHeckeGen_eq_sub, ← hneg_rt,
        SkewMonoidAlgebra.single_neg, SkewMonoidAlgebra.single_neg]; abel
    rw [← hconj]
    exact neg_mem (mul_mem (mul_mem (single_mem_nilHeckeSubring R₀ P Λ b _)
      (nilHeckeGen_mem_nilHeckeSubring R₀ P Λ b (some i')))
      (single_mem_nilHeckeSubring R₀ P Λ b _))
  · rw [affineLinearNilHeckeGen_some]
    exact nilHeckeGen_mem_nilHeckeSubring R₀ P Λ b (some i)

/-- **Inductive Pontryagin closure on Schubert generators**: for every `u ∈ W_af⁻` and
`y ∈ H^T_int(Gr)`, the Pontryagin product `ξ_u * y` lies in `H^T_int(Gr)`. -/
theorem affineSchubertClass_mul_mem_affineGrassmannianHomology (u : GrassmannianCosetRep P b)
    {y : AddMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) (P.corootSpan ℤ)}
    (hy : y ∈ affineGrassmannianHomology R₀ P Λ b) :
    affineSchubertClass R₀ P Λ b u.1 * y ∈ affineGrassmannianHomology R₀ P Λ b := by
  let cs := affineCoxeterSystem P b
  suffices h : ∀ n : ℕ, ∀ v : GrassmannianCosetRep P b, cs.length v.1 = n →
      ∀ z ∈ affineGrassmannianHomology R₀ P Λ b,
        affineSchubertClass R₀ P Λ b v.1 * z ∈ affineGrassmannianHomology R₀ P Λ b from
    h (cs.length u.1) u rfl y hy
  intro n; induction n with
  | zero =>
    intro v hv z hz
    rw [cs.length_eq_zero_iff.mp hv, affineSchubertClass_one, etaZero_def,
      ← AddMonoidAlgebra.one_def, one_mul]; exact hz
  | succ n ih =>
    intro v hv z hz
    obtain ⟨ω, hω, hvω⟩ := cs.exists_isReduced v.1
    cases ω with
    | nil =>
      have h0 : cs.length v.1 = 0 := by rw [hvω, hω.eq]; rfl
      omega
    | cons a ω' =>
      have hu' : IsGrassmannianCosetRep P b (cs.wordProd ω') :=
        isGrassmannianCosetRep_of_cons_isReduced P b hω (hvω ▸ v.2)
      have hω'_len : ω'.length = n := by
        have hlen := hω.eq; rw [← hvω, hv, List.length_cons] at hlen; omega
      have hlen' : cs.length (cs.wordProd ω') = n := by
        have hle := cs.length_wordProd_le ω'
        have hstep := cs.length_simple_mul (cs.wordProd ω') a
        have hlen_cons : cs.length (cs.simple a * cs.wordProd ω') = n + 1 := by
          rw [← cs.wordProd_cons, ← hvω, hv]
        rcases hstep with hstep | hstep <;> omega
      have hξ_step : affineSchubertClass R₀ P Λ b v.1 =
          nilHeckeGen R₀ P Λ b a • affineSchubertClass R₀ P Λ b (cs.wordProd ω') := by
        rw [hvω, affineSchubertClass_eq_nilHeckeWordProd_smul_etaZero R₀ P Λ b hω,
          nilHeckeWordProd_cons, mul_smul,
          ← affineSchubertClass_eq_nilHeckeWordProd_smul_etaZero R₀ P Λ b
            (hlen'.trans hω'_len.symm)]
      rw [hξ_step, nilHeckeGen_smul_mul_eq R₀ P Λ b a]
      exact add_mem
        (nilHeckeSubring_smul_mem_affineGrassmannianHomology R₀ P Λ b
          (nilHeckeGen_mem_nilHeckeSubring R₀ P Λ b a)
          (ih ⟨cs.wordProd ω', hu'⟩ hlen' _
            (nilHeckeSubring_smul_mem_affineGrassmannianHomology R₀ P Λ b
              (single_mem_nilHeckeSubring R₀ P Λ b _) hz)))
        (ih ⟨cs.wordProd ω', hu'⟩ hlen' _
          (nilHeckeSubring_smul_mem_affineGrassmannianHomology R₀ P Λ b
            (affineLinearNilHeckeGen_mem_nilHeckeSubring R₀ P Λ b a) hz))

/-- **Pontryagin product closure**: `affineGrassmannianHomology R₀ P Λ b` is closed under
multiplication in `K[Q^∨]`. -/
theorem mul_mem_affineGrassmannianHomology
    {x y : AddMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) (P.corootSpan ℤ)}
    (hx : x ∈ affineGrassmannianHomology R₀ P Λ b)
    (hy : y ∈ affineGrassmannianHomology R₀ P Λ b) :
    x * y ∈ affineGrassmannianHomology R₀ P Λ b := by
  rw [affineGrassmannianHomology_def] at hx
  refine Submodule.span_induction (p := fun z _ ↦ z * y ∈ affineGrassmannianHomology R₀ P Λ b) ?_
    (by rw [zero_mul]; exact zero_mem _)
    (fun _ _ _ _ ih₁ ih₂ ↦ by rw [add_mul]; exact add_mem ih₁ ih₂)
    (fun s _ _ ih ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ s ih) hx
  rintro _ ⟨u, hu, rfl⟩
  exact affineSchubertClass_mul_mem_affineGrassmannianHomology R₀ P Λ b ⟨u, hu⟩ hy

/-- **Integral Pontryagin `S`-subalgebra `H^T_int(Gr) ⊆ K[Q^∨]`** of equivariant affine
Grassmannian homology. -/
noncomputable def affineGrassmannianSubalgebra :
    Subalgebra (SymmetricAlgebra R₀ Λ)
      (AddMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) (P.corootSpan ℤ)) where
  carrier := affineGrassmannianHomology R₀ P Λ b
  mul_mem' hx hy := mul_mem_affineGrassmannianHomology R₀ P Λ b hx hy
  one_mem' := by
    change (1 : AddMonoidAlgebra _ _) ∈ affineGrassmannianHomology R₀ P Λ b
    rw [AddMonoidAlgebra.one_def, ← etaZero_def]
    exact etaZero_mem_affineGrassmannianHomology R₀ P Λ b
  add_mem' hx hy := add_mem hx hy
  zero_mem' := zero_mem _
  algebraMap_mem' s := by
    change algebraMap _ _ s ∈ affineGrassmannianHomology R₀ P Λ b
    rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def, ← etaZero_def]
    exact Submodule.smul_mem _ s (etaZero_mem_affineGrassmannianHomology R₀ P Λ b)

@[simp] theorem toSubmodule_affineGrassmannianSubalgebra :
    (affineGrassmannianSubalgebra R₀ P Λ b).toSubmodule =
      affineGrassmannianHomology R₀ P Λ b := (rfl)

@[simp, grind =] theorem mem_affineGrassmannianSubalgebra_iff
    {x : AddMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) (P.corootSpan ℤ)} :
    x ∈ affineGrassmannianSubalgebra R₀ P Λ b ↔ x ∈ affineGrassmannianHomology R₀ P Λ b := Iff.rfl

theorem affineSchubertClass_mem_affineGrassmannianSubalgebra {u : P.affineWeylGroup}
    (hu : IsGrassmannianCosetRep P b u) :
    affineSchubertClass R₀ P Λ b u ∈ affineGrassmannianSubalgebra R₀ P Λ b :=
  (mem_affineGrassmannianSubalgebra_iff R₀ P Λ b).mpr
    (affineSchubertClass_mem_affineGrassmannianHomology R₀ P Λ b hu)

theorem etaFixedPoint_mem_affineGrassmannianSubalgebra (μ : P.corootSpan ℤ) :
    AddMonoidAlgebra.single μ (1 : FractionRing (SymmetricAlgebra R₀ Λ)) ∈
      affineGrassmannianSubalgebra R₀ P Λ b :=
  (mem_affineGrassmannianSubalgebra_iff R₀ P Λ b).mpr
    (etaFixedPoint_mem_affineGrassmannianHomology R₀ P Λ b μ)

private noncomputable def affineGrassmannianSubalgebraEquivHomology :
    affineGrassmannianSubalgebra R₀ P Λ b ≃ₗ[SymmetricAlgebra R₀ Λ]
      affineGrassmannianHomology R₀ P Λ b where
  toFun x := ⟨x.1, (mem_affineGrassmannianSubalgebra_iff R₀ P Λ b).mp x.2⟩
  invFun x := ⟨x.1, (mem_affineGrassmannianSubalgebra_iff R₀ P Λ b).mpr x.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- The affine Schubert `S`-basis `{ξ_u}_{u ∈ W_af⁻}` of `affineGrassmannianSubalgebra`. -/
noncomputable def affineSchubertSubalgBasisS :
    Module.Basis (GrassmannianCosetRep P b) (SymmetricAlgebra R₀ Λ)
      (affineGrassmannianSubalgebra R₀ P Λ b) :=
  (affineSchubertBasisS R₀ P Λ b).map (affineGrassmannianSubalgebraEquivHomology R₀ P Λ b).symm

@[simp, grind =] theorem affineSchubertSubalgBasisS_apply (u : GrassmannianCosetRep P b) :
    affineSchubertSubalgBasisS R₀ P Λ b u =
      ⟨affineSchubertClass R₀ P Λ b u.1,
        affineSchubertClass_mem_affineGrassmannianSubalgebra R₀ P Λ b u.2⟩ := by
  apply Subtype.ext
  change (affineSchubertBasisS R₀ P Λ b u :
    AddMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) (P.corootSpan ℤ)) = _
  simp

theorem affineSchubertSubalgBasisS_one :
    affineSchubertSubalgBasisS R₀ P Λ b ⟨1, isGrassmannianCosetRep_one P b⟩ = 1 := by
  apply Subtype.ext; rw [affineSchubertSubalgBasisS_apply]
  change affineSchubertClass R₀ P Λ b 1 = (1 : AddMonoidAlgebra _ _)
  rw [affineSchubertClass_one, etaZero_def]; rfl

/-- Fixed-point class `η_μ = AddMonoidAlgebra.single μ 1` viewed in
`affineGrassmannianSubalgebra R₀ P Λ b`. -/
noncomputable def etaFixedPointSubalg (μ : P.corootSpan ℤ) :
    affineGrassmannianSubalgebra R₀ P Λ b :=
  ⟨AddMonoidAlgebra.single μ 1, etaFixedPoint_mem_affineGrassmannianSubalgebra R₀ P Λ b μ⟩

theorem etaFixedPointSubalg_def (μ : P.corootSpan ℤ) :
    etaFixedPointSubalg R₀ P Λ b μ =
      ⟨AddMonoidAlgebra.single μ 1, etaFixedPoint_mem_affineGrassmannianSubalgebra R₀ P Λ b μ⟩ :=
  (rfl)

@[simp, grind =] theorem coe_etaFixedPointSubalg (μ : P.corootSpan ℤ) :
    (etaFixedPointSubalg R₀ P Λ b μ :
      AddMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) (P.corootSpan ℤ)) =
      AddMonoidAlgebra.single μ 1 := (rfl)

@[simp] theorem etaFixedPointSubalg_zero : etaFixedPointSubalg R₀ P Λ b 0 = 1 :=
  Subtype.ext (by rw [coe_etaFixedPointSubalg]; rfl)

@[simp] theorem etaFixedPointSubalg_add (μ₁ μ₂ : P.corootSpan ℤ) :
    etaFixedPointSubalg R₀ P Λ b (μ₁ + μ₂) =
      etaFixedPointSubalg R₀ P Λ b μ₁ * etaFixedPointSubalg R₀ P Λ b μ₂ := by
  apply Subtype.ext
  change AddMonoidAlgebra.single (μ₁ + μ₂) (1 : FractionRing (SymmetricAlgebra R₀ Λ)) =
    AddMonoidAlgebra.single μ₁ 1 * AddMonoidAlgebra.single μ₂ 1
  rw [AddMonoidAlgebra.single_mul_single, one_mul]

section Descent

variable {B : Type*} [CommRing B] [Algebra (SymmetricAlgebra R₀ Λ) B]
  (Ψ : affineGrassmannianSubalgebra R₀ P Λ b →ₗ[SymmetricAlgebra R₀ Λ] B)
  (b_map : P.corootSpan ℤ → B)
  (hb0 : b_map 0 = 1) (hbmul : ∀ μ₁ μ₂, b_map (μ₁ + μ₂) = b_map μ₁ * b_map μ₂)
  (hloc : ∀ u : GrassmannianCosetRep P b,
    (1 : FractionRing (SymmetricAlgebra R₀ Λ)) ⊗ₜ[SymmetricAlgebra R₀ Λ]
        Ψ (affineSchubertSubalgBasisS R₀ P Λ b u) =
      ∑ μ ∈ (affineSchubertClass R₀ P Λ b u.1).coeff.support,
        (affineSchubertClass R₀ P Λ b u.1).coeff μ ⊗ₜ[SymmetricAlgebra R₀ Λ] b_map μ)

include hloc in
private lemma includeRight_comp_eq_localizedEvalAlgHom
    (x : affineGrassmannianSubalgebra R₀ P Λ b) :
    Algebra.TensorProduct.includeRight (R := SymmetricAlgebra R₀ Λ)
        (A := FractionRing (SymmetricAlgebra R₀ Λ)) (B := B) (Ψ x) =
      localizedEvalAlgHom R₀ P Λ b_map hb0 hbmul x.1 := by
  let S := SymmetricAlgebra R₀ Λ; let K := FractionRing S
  let f₁ : affineGrassmannianSubalgebra R₀ P Λ b →ₗ[S] K ⊗[S] B :=
    (Algebra.TensorProduct.includeRight (R := S) (A := K) (B := B)).toLinearMap.comp Ψ
  let f₂ : affineGrassmannianSubalgebra R₀ P Λ b →ₗ[S] K ⊗[S] B :=
    ((localizedEvalAlgHom R₀ P Λ b_map hb0 hbmul).restrictScalars S).toLinearMap.comp
      (affineGrassmannianSubalgebra R₀ P Λ b).val.toLinearMap
  have heq : f₁ = f₂ := (affineSchubertSubalgBasisS R₀ P Λ b).ext fun u ↦ by
    change (1 : K) ⊗ₜ[S] Ψ (affineSchubertSubalgBasisS R₀ P Λ b u) =
      localizedEvalAlgHom R₀ P Λ b_map hb0 hbmul (affineSchubertSubalgBasisS R₀ P Λ b u).1
    rw [hloc u, affineSchubertSubalgBasisS_apply, localizedEvalAlgHom_apply]
  exact DFunLike.congr_fun heq x

section WithInjective

variable (hinj : Injective (Algebra.TensorProduct.includeRight
  (R := SymmetricAlgebra R₀ Λ) (A := FractionRing (SymmetricAlgebra R₀ Λ)) (B := B)))

include Ψ b_map hb0 hbmul hloc hinj

/-- **Fixed-point evaluation descent**: under the localized basis hypothesis and injectivity of
`B → K ⊗[S] B`, `Ψ` evaluates `etaFixedPointSubalg μ` to `b_map μ`. -/
theorem eval_etaFixedPointSubalg_of_localized (μ : P.corootSpan ℤ) :
    Ψ (etaFixedPointSubalg R₀ P Λ b μ) = b_map μ := by
  apply hinj
  rw [includeRight_comp_eq_localizedEvalAlgHom R₀ P Λ b Ψ b_map hb0 hbmul hloc,
    coe_etaFixedPointSubalg, localizedEvalAlgHom_single, Algebra.TensorProduct.includeRight_apply]

/-- **Multiplicative unit descent**: under the localized basis hypothesis and injectivity of
`B → K ⊗[S] B`, `Ψ 1 = 1`. -/
theorem map_one_of_localized : Ψ 1 = 1 := by
  rw [← etaFixedPointSubalg_zero R₀ P Λ b,
    eval_etaFixedPointSubalg_of_localized R₀ P Λ b Ψ b_map hb0 hbmul hloc hinj 0, hb0]

/-- **Multiplicativity descent**: under the localized basis hypothesis and injectivity of
`B → K ⊗[S] B`, `Ψ` preserves Pontryagin products: `Ψ (x * y) = Ψ x * Ψ y`. -/
theorem map_mul_of_localized (x y : affineGrassmannianSubalgebra R₀ P Λ b) :
    Ψ (x * y) = Ψ x * Ψ y := by
  apply hinj
  rw [includeRight_comp_eq_localizedEvalAlgHom R₀ P Λ b Ψ b_map hb0 hbmul hloc,
    Subalgebra.coe_mul, map_mul,
    ← includeRight_comp_eq_localizedEvalAlgHom R₀ P Λ b Ψ b_map hb0 hbmul hloc x,
    ← includeRight_comp_eq_localizedEvalAlgHom R₀ P Λ b Ψ b_map hb0 hbmul hloc y, ← map_mul]

/-- **Localization-to-integral algebra homomorphism descent**: promotes an `S`-linear map
`Ψ : affineGrassmannianSubalgebra R₀ P Λ b →ₗ[S] B` to an `S`-algebra homomorphism once it agrees
after scalar extension to `K ⊗[S] B` with a multiplicative fixed-point evaluation `b_map`. -/
noncomputable def algHomOfLocalizedEval :
    affineGrassmannianSubalgebra R₀ P Λ b →ₐ[SymmetricAlgebra R₀ Λ] B :=
  AlgHom.ofLinearMap Ψ
    (map_one_of_localized R₀ P Λ b Ψ b_map hb0 hbmul hloc hinj)
    (map_mul_of_localized R₀ P Λ b Ψ b_map hb0 hbmul hloc hinj)

@[simp] theorem algHomOfLocalizedEval_apply (x : affineGrassmannianSubalgebra R₀ P Λ b) :
    algHomOfLocalizedEval R₀ P Λ b Ψ b_map hb0 hbmul hloc hinj x = Ψ x := (rfl)

@[simp] theorem toLinearMap_algHomOfLocalizedEval :
    (algHomOfLocalizedEval R₀ P Λ b Ψ b_map hb0 hbmul hloc hinj).toLinearMap = Ψ := (rfl)

end WithInjective
end Descent

/-- **General parabolic Peterson `S`-linear map** `Φ_J : H^T_int(Gr) →ₗ[S] QH_T(G/P_J)[Eff_J⁻¹]`,
sending `ξ_{w t_λ}` (`w t_λ ∈ W_af⁻`) to `q^{λ + Q_J^∨} σ_{w̃}` when `(w, λ) ∈ (W^J)_af` and to `0`
otherwise. -/
noncomputable def petersonLinearMap (J : Set b.support) :
    affineGrassmannianSubalgebra R₀ P Λ b →ₗ[SymmetricAlgebra R₀ Λ]
      b.LocalizedQuantumModule (SymmetricAlgebra R₀ Λ) J :=
  (affineSchubertSubalgBasisS R₀ P Λ b).constr (SymmetricAlgebra R₀ Λ) fun u ↦
    let p := P.weylPointTransEquiv.symm u.1
    @ite _ (b.IsParabolicAffine J p.1 p.2) (Classical.propDecidable _)
      (b.quantumMonomial (SymmetricAlgebra R₀ Λ) J (b.corootQuotientMk J p.2) •
        b.localizedSchubertClass (SymmetricAlgebra R₀ Λ) J (b.minParabolicCosetRep J p.1))
      0

theorem petersonLinearMap_def (J : Set b.support) :
    petersonLinearMap R₀ P Λ b J =
      (affineSchubertSubalgBasisS R₀ P Λ b).constr (SymmetricAlgebra R₀ Λ) fun u ↦
        let p := P.weylPointTransEquiv.symm u.1
        @ite _ (b.IsParabolicAffine J p.1 p.2) (Classical.propDecidable _)
          (b.quantumMonomial (SymmetricAlgebra R₀ Λ) J (b.corootQuotientMk J p.2) •
            b.localizedSchubertClass (SymmetricAlgebra R₀ Λ) J (b.minParabolicCosetRep J p.1))
          0 := (rfl)

/-- Evaluation of `petersonLinearMap` on `ξ_{w t_λ}` when `(w, λ) ∈ (W^J)_af`. -/
theorem petersonLinearMap_affineSchubertClass_of_isParabolicAffine (J : Set b.support)
    {w : P.weylGroup} {lam : P.corootSpan ℤ}
    (hu : IsGrassmannianCosetRep P b (P.weylPointTrans w lam))
    (hpa : b.IsParabolicAffine J w lam) :
    petersonLinearMap R₀ P Λ b J
      ⟨affineSchubertClass R₀ P Λ b (P.weylPointTrans w lam),
        affineSchubertClass_mem_affineGrassmannianSubalgebra R₀ P Λ b hu⟩ =
      b.quantumMonomial (SymmetricAlgebra R₀ Λ) J (b.corootQuotientMk J lam) •
        b.localizedSchubertClass (SymmetricAlgebra R₀ Λ) J (b.minParabolicCosetRep J w) := by
  rw [← affineSchubertSubalgBasisS_apply R₀ P Λ b ⟨P.weylPointTrans w lam, hu⟩,
    petersonLinearMap_def, Module.Basis.constr_basis]
  have hp : P.weylPointTransEquiv.symm (P.weylPointTrans w lam) = (w, lam) := by
    rw [← P.weylPointTransEquiv_apply (w, lam), Equiv.symm_apply_apply]
  dsimp only; simp only [hp, hpa, ↓reduceIte]

/-- Vanishing of `petersonLinearMap` on `ξ_{w t_λ}` when `(w, λ) ∉ (W^J)_af`. -/
theorem petersonLinearMap_affineSchubertClass_of_not_isParabolicAffine (J : Set b.support)
    {w : P.weylGroup} {lam : P.corootSpan ℤ}
    (hu : IsGrassmannianCosetRep P b (P.weylPointTrans w lam))
    (hpa : ¬b.IsParabolicAffine J w lam) :
    petersonLinearMap R₀ P Λ b J
      ⟨affineSchubertClass R₀ P Λ b (P.weylPointTrans w lam),
        affineSchubertClass_mem_affineGrassmannianSubalgebra R₀ P Λ b hu⟩ = 0 := by
  rw [← affineSchubertSubalgBasisS_apply R₀ P Λ b ⟨P.weylPointTrans w lam, hu⟩,
    petersonLinearMap_def, Module.Basis.constr_basis]
  have hp : P.weylPointTransEquiv.symm (P.weylPointTrans w lam) = (w, lam) := by
    rw [← P.weylPointTransEquiv_apply (w, lam), Equiv.symm_apply_apply]
  dsimp only; simp only [hp, hpa, ↓reduceIte]

theorem petersonLinearMap_empty_affineSchubertClass
    {w : P.weylGroup} {lam : P.corootSpan ℤ}
    (hu : IsGrassmannianCosetRep P b (P.weylPointTrans w lam)) :
    petersonLinearMap R₀ P Λ b ∅
      ⟨affineSchubertClass R₀ P Λ b (P.weylPointTrans w lam),
        affineSchubertClass_mem_affineGrassmannianSubalgebra R₀ P Λ b hu⟩ =
      b.quantumMonomial (SymmetricAlgebra R₀ Λ) ∅ (b.corootQuotientMk ∅ lam) •
        b.localizedSchubertClass (SymmetricAlgebra R₀ Λ) ∅ (b.minParabolicCosetRep ∅ w) :=
  petersonLinearMap_affineSchubertClass_of_isParabolicAffine R₀ P Λ b ∅ hu
    (b.isParabolicAffine_empty w lam)

@[simp] theorem petersonLinearMap_one (J : Set b.support) :
    petersonLinearMap R₀ P Λ b J 1 =
      b.localizedSchubertClass (SymmetricAlgebra R₀ Λ) J 1 := by
  have hu : IsGrassmannianCosetRep P b (P.weylPointTrans 1 0) := by
    rw [P.weylPointTrans_one_zero]; exact isGrassmannianCosetRep_one P b
  have h1 : (1 : affineGrassmannianSubalgebra R₀ P Λ b) =
      ⟨affineSchubertClass R₀ P Λ b (P.weylPointTrans 1 0),
        affineSchubertClass_mem_affineGrassmannianSubalgebra R₀ P Λ b hu⟩ := by
    apply Subtype.ext
    change (1 : AddMonoidAlgebra _ _) = affineSchubertClass R₀ P Λ b (P.weylPointTrans 1 0)
    rw [P.weylPointTrans_one_zero, affineSchubertClass_one, etaZero_def]; rfl
  rw [h1, petersonLinearMap_affineSchubertClass_of_isParabolicAffine R₀ P Λ b J hu
    (b.isParabolicAffine_one_zero J), map_zero, b.quantumMonomial_zero,
    b.minParabolicCosetRep_one, one_smul]

end BruhatBasisAndClosure

/-! ### 5. Concrete rational `A₂` witness -/

section RationalA2Witness

/-- Concrete rational `A₂` witness verifying:
1. Pontryagin closure for `ξ_{s₀} * ξ_{s₀}`;
2. additivity of `etaFixedPointSubalg` on `α₀^∨ + α₁^∨`;
3. nonzero evaluation of `petersonLinearMap` at `1` on `J₀ = {α₀}`;
4. zero evaluation of `petersonLinearMap` at `ξ_{t_{-α₀^∨ - α₁^∨}}` on `J₀ = {α₀}`. -/
theorem a2_affineHomologyBasis_witness :
    let ht : (DynkinType.A 2).Valid := by decide
    let _ : Nonempty (Fin (DynkinType.A 2).numRoots) := ⟨⟨0, by decide⟩⟩
    let _ : IsScalarTower ℚ ℚ (Fin (DynkinType.A 2).rank → ℚ) := IsScalarTower.left _
    let P := (DynkinType.A 2).rationalRootSystem ht
    let b := (DynkinType.A 2).rationalBase ht
    let Λ : Submodule ℚ (Fin (DynkinType.A 2).rank → ℚ) := ⊤
    let e := (DynkinType.A 2).simpleSupportEquiv ht
    let α₀ : b.support := e ⟨0, by decide⟩
    let α₁ : b.support := e ⟨1, by decide⟩
    let J₀ : Set b.support := {α₀}
    let lam : P.corootSpan ℤ := -(P.corootSpanMem ℤ α₀.1 + P.corootSpanMem ℤ α₁.1)
    affineSchubertClass ℚ P Λ b (affineSimpleRefl P b none) *
        affineSchubertClass ℚ P Λ b (affineSimpleRefl P b none) ∈
      affineGrassmannianHomology ℚ P Λ b ∧
    etaFixedPointSubalg ℚ P Λ b (P.corootSpanMem ℤ α₀.1 + P.corootSpanMem ℤ α₁.1) =
      etaFixedPointSubalg ℚ P Λ b (P.corootSpanMem ℤ α₀.1) *
        etaFixedPointSubalg ℚ P Λ b (P.corootSpanMem ℤ α₁.1) ∧
    petersonLinearMap ℚ P Λ b J₀ 1 ≠ 0 ∧
    ∃ hu : IsGrassmannianCosetRep P b (P.weylPointTrans 1 lam),
      petersonLinearMap ℚ P Λ b J₀
        ⟨affineSchubertClass ℚ P Λ b (P.weylPointTrans 1 lam),
          affineSchubertClass_mem_affineGrassmannianSubalgebra ℚ P Λ b hu⟩ = 0 := by
  have ht : (DynkinType.A 2).Valid := by decide
  let _ : Nonempty (Fin (DynkinType.A 2).numRoots) := ⟨⟨0, by decide⟩⟩
  let _ : IsScalarTower ℚ ℚ (Fin (DynkinType.A 2).rank → ℚ) := IsScalarTower.left _
  let P := (DynkinType.A 2).rationalRootSystem ht
  let b := (DynkinType.A 2).rationalBase ht
  let Λ : Submodule ℚ (Fin (DynkinType.A 2).rank → ℚ) := ⊤
  let e := (DynkinType.A 2).simpleSupportEquiv ht
  let α₀ : b.support := e ⟨0, by decide⟩; let α₁ : b.support := e ⟨1, by decide⟩
  let J₀ : Set b.support := {α₀}
  let lam : P.corootSpan ℤ := -(P.corootSpanMem ℤ α₀.1 + P.corootSpanMem ℤ α₁.1)
  have hclosure :
      affineSchubertClass ℚ P Λ b (affineSimpleRefl P b none) *
          affineSchubertClass ℚ P Λ b (affineSimpleRefl P b none) ∈
        affineGrassmannianHomology ℚ P Λ b :=
    mul_mem_affineGrassmannianHomology ℚ P Λ b
      (affineSchubertClass_mem_affineGrassmannianHomology ℚ P Λ b
        (isGrassmannianCosetRep_affineSimpleRefl_none P b))
      (affineSchubertClass_mem_affineGrassmannianHomology ℚ P Λ b
        (isGrassmannianCosetRep_affineSimpleRefl_none P b))
  have hne_one : petersonLinearMap ℚ P Λ b J₀ 1 ≠ 0 := by
    rw [petersonLinearMap_one]; intro h0
    have hcoeff := congrArg (fun z : b.LocalizedQuantumModule (SymmetricAlgebra ℚ Λ) J₀ ↦
      (z 1).coeff 0) h0
    simp only [b.localizedSchubertClass_def, Finsupp.single_eq_same, Finsupp.zero_apply,
      AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
      at hcoeff
    exact one_ne_zero hcoeff
  have hpair (i j : Fin (DynkinType.A 2).rank) (hij : i ≠ j) :
      P.pairing (e i).1 (e j).1 = -1 := by
    have hA : (DynkinType.A 2).cartanMatrix i j = -1 := by
      rw [DynkinType.cartanMatrix_A 2]
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
    rw [← P.algebraMap_pairingIn ℤ,
      show P.pairingIn ℤ (e i).1 (e j).1 = -1 from
        (DynkinType.cartanMatrix_rationalBase (DynkinType.A 2) ht i j).trans hA]; norm_num
  have hlam (k : Fin (DynkinType.A 2).rank) : P.root' (e k).1 lam.1 = -1 := by
    change P.root' (e k).1 (-(P.coroot α₀.1 + P.coroot α₁.1)) = -1
    rw [map_neg, map_add, P.root'_coroot_eq_pairing, P.root'_coroot_eq_pairing]
    fin_cases k
    · rw [P.pairing_same, hpair ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)]; norm_num
    · rw [hpair ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide), P.pairing_same]; norm_num
  have hu : IsGrassmannianCosetRep P b (P.weylPointTrans 1 lam) := by
    rw [isGrassmannianCosetRep_weylPointTrans_iff_intPair]; intro β hβ
    have hpos : b.IsPos (P.weylGroupToPerm 1 β) := by
      rw [map_one]; exact (mem_posRoots P b β).mp hβ
    refine ⟨fun _ ↦ ?_, fun hn ↦ (hn hpos).elim⟩
    obtain ⟨f, -, hf⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P b hβ
    change P.toLinearMap (P.root β) lam.1 ≤ 0
    rw [hf, map_sum, LinearMap.sum_apply, ← Finset.sum_coe_sort b.support]
    refine Finset.sum_nonpos fun s _ ↦ ?_
    rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
    obtain ⟨k, rfl⟩ := e.surjective s
    refine mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ?_
    change P.root' (e k).1 lam.1 ≤ 0; rw [hlam k]; norm_num
  have hnot_pa : ¬b.IsParabolicAffine J₀ 1 lam := by
    intro hpa; rw [b.isParabolicAffine_iff] at hpa
    have h0 := (hpa α₀.1 (b.mem_leviPosRoots_of_mem (mem_singleton α₀))).2
      (by rw [map_one]; exact b.isPos_of_mem_support α₀.2)
    rw [hlam ⟨0, by decide⟩] at h0; norm_num at h0
  exact ⟨hclosure, etaFixedPointSubalg_add ℚ P Λ b _ _, hne_one, hu,
    petersonLinearMap_affineSchubertClass_of_not_isParabolicAffine ℚ P Λ b J₀ hu hnot_pa⟩

end RationalA2Witness

end RootPairing.AffineNilHecke
