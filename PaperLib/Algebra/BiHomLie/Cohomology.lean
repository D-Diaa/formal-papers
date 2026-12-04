module

public import PaperLib.Algebra.BiHomLie.FrolicherNijenhuis
public import PaperLib.Algebra.BiHomLie.Nijenhuis
public import PaperLib.Algebra.DifferentialGraded.FilteredLie

import PaperLib.Algebra.BiHomLie.Simple3D

/-!
# BiHom-Lie Equivariant Cochains, Frölicher–Nijenhuis Bracket, and Nijenhuis Cohomology

This module constructs the equivariant cochain complex of a BiHom-algebra, the degree-`0`
BiHom–Frölicher–Nijenhuis graded Lie algebra on regular multiplicative BiHom-Lie algebras, the
Maurer–Cartan characterization of Nijenhuis operators, and the Nijenhuis differential graded Lie
algebra and cohomology complex:

1. **Equivariant endomorphisms and alternating cochains** (`PaperLib.BiHomAlgebra.BiHomEnd`,
   `PaperLib.BiHomAlgebra.BiHomCochain`, `PaperLib.BiHomAlgebra.BiHomCochainComplex`,
   `PaperLib.BiHomAlgebra.biHomCochainPiece`): for any BiHom-algebra `B` over a commutative ring
   `R`, `BiHomCochain B n` is the `R`-submodule of alternating maps `f : L [⋀^Fin n]→ₗ[R] L`
   satisfying `f ∘ α^{\otimes n} = α ∘ f` and `f ∘ β^{\otimes n} = β ∘ f`, with
   `BiHomCochain B 1 ≃ₗ[R] BiHomEnd B` and internal `ℤ`-graded decomposition
   `DirectSum.Decomposition (biHomCochainPiece B)`.
2. **BiHom–Frölicher–Nijenhuis graded Lie algebra** (`PaperLib.BiHomAlgebra.fnBracketAt`,
   `PaperLib.BiHomAlgebra.fnBracket`, `PaperLib.BiHomAlgebra.isGradedLieAlgebra_fnBracket`): when
   `B` is regular multiplicative BiHom-Lie with `Invertible (2 : R)`, transports
   `LieAlgebra.fnBracket` across `PaperLib.BiHomAlgebra.UntwistedLie R L B` and proves closure on
   equivariant cochains via `LieAlgebra.fnBracketAt_compLinearMap`, establishing
   `TauCeti.IsGradedLieAlgebra (biHomCochainPiece B) 0 B.fnBracket`.
3. **Maurer–Cartan characterization and Nijenhuis cohomology**
   (`PaperLib.BiHomAlgebra.fnBracket_self_one_eq_zero_iff`,
   `PaperLib.BiHomAlgebra.isShiftedMaurerCartan_iff_isNijenhuis`,
   `PaperLib.BiHomAlgebra.nijenhuisDiff`, `PaperLib.BiHomAlgebra.isDGLieAlgebra_nijenhuisDiff`,
   `PaperLib.BiHomAlgebra.nijenhuisDiff_sq_zero`, `PaperLib.BiHomAlgebra.NijenhuisCohomology`):
   proves `[N, N]_{FN} = 0 ↔ B.IsNijenhuis N`, identifies Nijenhuis operators with shifted
   Maurer–Cartan elements in degree `1`, constructs the DG Lie differential `d_N = [N, -]_{FN}`
   with `d_N² = 0`, and defines the Nijenhuis cohomology `NijenhuisCohomology B N` together with
   nontrivial positive and negative witnesses.

## Main declarations

- `PaperLib.BiHomAlgebra.BiHomEnd`, `PaperLib.BiHomAlgebra.BiHomCochain`,
  `PaperLib.BiHomAlgebra.biHomCochainOneEquiv`, `PaperLib.BiHomAlgebra.BiHomCochainComplex`,
  `PaperLib.BiHomAlgebra.biHomCochainPiece`,
  `PaperLib.BiHomAlgebra.instDecompositionBiHomCochainComplex`.
- `PaperLib.BiHomAlgebra.fnBracketAt`, `PaperLib.BiHomAlgebra.fnBracket`,
  `PaperLib.BiHomAlgebra.fnBracket_lof_lof`, `PaperLib.BiHomAlgebra.isGradedLieAlgebra_fnBracket`.
- `PaperLib.BiHomAlgebra.fnBracketAt_one_one_apply`,
  `PaperLib.BiHomAlgebra.fnBracket_self_one_eq_zero_iff`,
  `PaperLib.BiHomAlgebra.isShiftedMaurerCartan_iff_isNijenhuis`,
  `PaperLib.BiHomAlgebra.nijenhuisDiff`, `PaperLib.BiHomAlgebra.isDGLieAlgebra_nijenhuisDiff`,
  `PaperLib.BiHomAlgebra.nijenhuisDiff_sq_zero`, `PaperLib.BiHomAlgebra.NijenhuisCohomology`,
  `PaperLib.BiHomAlgebra.nijenhuisCohomologyMk`.
- `PaperLib.BiHomAlgebra.exists_nontrivial_fn_mc_and_non_mc_witness`.
-/

@[expose] public section

open scoped DirectSum

universe u v

namespace PaperLib.BiHomAlgebra

/-! ### 1. Equivariant Endomorphisms and Alternating Cochain Complex -/

section EquivariantCochains

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]

/-- The `R`-submodule of linear endomorphisms `N : L →ₗ[R] L` commuting with both twists
`B.leftTwist` ($\alpha$) and `B.rightTwist` ($\beta$). -/
def BiHomEnd (B : BiHomAlgebra R L) : Submodule R (L →ₗ[R] L) where
  carrier := {N | N.comp B.leftTwist = B.leftTwist.comp N ∧
    N.comp B.rightTwist = B.rightTwist.comp N}
  zero_mem' := by simp
  add_mem' {P Q} hP hQ := by
    refine ⟨?_, ?_⟩
    · ext x
      have hp := congrArg (· x) hP.1
      have hq := congrArg (· x) hQ.1
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add] at hp hq ⊢
      rw [hp, hq]
    · ext x
      have hp := congrArg (· x) hP.2
      have hq := congrArg (· x) hQ.2
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add] at hp hq ⊢
      rw [hp, hq]
  smul_mem' c {N} hN := by
    refine ⟨?_, ?_⟩
    · ext x
      have hn := congrArg (· x) hN.1
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul] at hn ⊢
      rw [hn]
    · ext x
      have hn := congrArg (· x) hN.2
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul] at hn ⊢
      rw [hn]

@[simp, grind =]
theorem mem_biHomEnd_iff (B : BiHomAlgebra R L) {N : L →ₗ[R] L} :
    N ∈ B.BiHomEnd ↔
      (∀ x : L, N (B.leftTwist x) = B.leftTwist (N x)) ∧
        (∀ x : L, N (B.rightTwist x) = B.rightTwist (N x)) := by
  change (N.comp B.leftTwist = B.leftTwist.comp N ∧ N.comp B.rightTwist = B.rightTwist.comp N) ↔ _
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun x ↦ congrArg (· x) h1, fun x ↦ congrArg (· x) h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨LinearMap.ext h1, LinearMap.ext h2⟩

/-- The `R`-submodule `C^n_{BiHom}(B, B)` of `n`-ary alternating maps `f : L [⋀^Fin n]→ₗ[R] L`
equivariant under both `B.leftTwist` ($\alpha$) and `B.rightTwist` ($\beta$):
`f ∘ α^{\otimes n} = α ∘ f` and `f ∘ β^{\otimes n} = β ∘ f`. -/
def BiHomCochain (B : BiHomAlgebra R L) (n : ℕ) : Submodule R (L [⋀^Fin n]→ₗ[R] L) where
  carrier := {f | f.compLinearMap B.leftTwist = B.leftTwist.compAlternatingMap f ∧
    f.compLinearMap B.rightTwist = B.rightTwist.compAlternatingMap f}
  zero_mem' := by
    refine ⟨?_, ?_⟩ <;> ext v <;> simp
  add_mem' {f g} hf hg := by
    refine ⟨?_, ?_⟩
    · ext v
      have hfv := congrArg (· v) hf.1
      have hgv := congrArg (· v) hg.1
      simp only [AlternatingMap.compLinearMap_apply, LinearMap.compAlternatingMap_apply,
        add_apply, map_add] at hfv hgv ⊢
      rw [hfv, hgv]
    · ext v
      have hfv := congrArg (· v) hf.2
      have hgv := congrArg (· v) hg.2
      simp only [AlternatingMap.compLinearMap_apply, LinearMap.compAlternatingMap_apply,
        add_apply, map_add] at hfv hgv ⊢
      rw [hfv, hgv]
  smul_mem' c {f} hf := by
    refine ⟨?_, ?_⟩
    · ext v
      have hfv := congrArg (· v) hf.1
      simp only [AlternatingMap.compLinearMap_apply, LinearMap.compAlternatingMap_apply,
        smul_apply, map_smul] at hfv ⊢
      rw [hfv]
    · ext v
      have hfv := congrArg (· v) hf.2
      simp only [AlternatingMap.compLinearMap_apply, LinearMap.compAlternatingMap_apply,
        smul_apply, map_smul] at hfv ⊢
      rw [hfv]

@[simp, grind =]
theorem mem_biHomCochain_iff (B : BiHomAlgebra R L) {n : ℕ} {f : L [⋀^Fin n]→ₗ[R] L} :
    f ∈ B.BiHomCochain n ↔
      (∀ v : Fin n → L, f (B.leftTwist ∘ v) = B.leftTwist (f v)) ∧
        (∀ v : Fin n → L, f (B.rightTwist ∘ v) = B.rightTwist (f v)) := by
  change (f.compLinearMap B.leftTwist = B.leftTwist.compAlternatingMap f ∧
    f.compLinearMap B.rightTwist = B.rightTwist.compAlternatingMap f) ↔ _
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun v ↦ congrArg (· v) h1, fun v ↦ congrArg (· v) h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨AlternatingMap.ext h1, AlternatingMap.ext h2⟩

/-- Convert a linear map `N : L →ₗ[R] L` into an alternating `1`-cochain `L [⋀^Fin 1]→ₗ[R] L`. -/
def linearMapToAltOne (N : L →ₗ[R] L) : L [⋀^Fin 1]→ₗ[R] L :=
  AlternatingMap.ofSubsingleton R L L (0 : Fin 1) N

@[simp, grind =]
theorem linearMapToAltOne_apply (N : L →ₗ[R] L) (v : Fin 1 → L) :
    linearMapToAltOne N v = N (v 0) := rfl

/-- Canonical `R`-linear equivalence between `1`-cochains `B.BiHomCochain 1` and equivariant
endomorphisms `B.BiHomEnd`. -/
def biHomCochainOneEquiv (B : BiHomAlgebra R L) : B.BiHomCochain 1 ≃ₗ[R] B.BiHomEnd where
  toFun f :=
    ⟨{ toFun := fun x ↦ f.1 ![x]
       map_add' := fun x y ↦ by
         have h := f.1.map_update_add ![0] 0 x y
         have h1 : Function.update (![0] : Fin 1 → L) 0 (x + y) = ![x + y] := by
           ext i; fin_cases i; rfl
         have h2 : Function.update (![0] : Fin 1 → L) 0 x = ![x] := by
           ext i; fin_cases i; rfl
         have h3 : Function.update (![0] : Fin 1 → L) 0 y = ![y] := by
           ext i; fin_cases i; rfl
         rwa [h1, h2, h3] at h
       map_smul' := fun c x ↦ by
         have h := f.1.map_update_smul ![0] 0 c x
         have h1 : Function.update (![0] : Fin 1 → L) 0 (c • x) = ![c • x] := by
           ext i; fin_cases i; rfl
         have h2 : Function.update (![0] : Fin 1 → L) 0 x = ![x] := by
           ext i; fin_cases i; rfl
         rwa [h1, h2] at h },
      (B.mem_biHomEnd_iff).mpr
        ⟨fun x ↦ by
          have h := ((B.mem_biHomCochain_iff).mp f.2).1 ![x]
          have hcomp : B.leftTwist ∘ ![x] = ![B.leftTwist x] := by ext i; fin_cases i; rfl
          simpa [hcomp] using h,
         fun x ↦ by
          have h := ((B.mem_biHomCochain_iff).mp f.2).2 ![x]
          have hcomp : B.rightTwist ∘ ![x] = ![B.rightTwist x] := by ext i; fin_cases i; rfl
          simpa [hcomp] using h⟩⟩
  invFun N :=
    ⟨linearMapToAltOne N.1, (B.mem_biHomCochain_iff).mpr
      ⟨fun v ↦ ((B.mem_biHomEnd_iff).mp N.2).1 (v 0),
       fun v ↦ ((B.mem_biHomEnd_iff).mp N.2).2 (v 0)⟩⟩
  left_inv f := by
    ext v
    have hv : ![v 0] = v := by ext i; fin_cases i; rfl
    change f.1 ![v 0] = f.1 v
    rw [hv]
  right_inv N := by
    apply Subtype.ext
    ext x
    rfl
  map_add' _ _ := by
    apply Subtype.ext
    ext x
    rfl
  map_smul' _ _ := by
    apply Subtype.ext
    ext x
    rfl

@[simp]
theorem biHomCochainOneEquiv_apply (B : BiHomAlgebra R L) (f : B.BiHomCochain 1) (x : L) :
    (B.biHomCochainOneEquiv f).1 x = f.1 ![x] := rfl

@[simp]
theorem biHomCochainOneEquiv_symm_apply (B : BiHomAlgebra R L) (N : B.BiHomEnd) (v : Fin 1 → L) :
    (B.biHomCochainOneEquiv.symm N).1 v = N.1 (v 0) := rfl

/-- The graded equivariant cochain complex `C^*_{BiHom}(B, B) = ⨁ n : ℕ, B.BiHomCochain n`. -/
abbrev BiHomCochainComplex (B : BiHomAlgebra R L) : Type _ :=
  ⨁ n : ℕ, B.BiHomCochain n

/-- The `ℤ`-grading on `B.BiHomCochainComplex`, sending degree `n : ℕ` to the `n`-cochain piece
and negative degrees to `⊥`. -/
def biHomCochainPiece (B : BiHomAlgebra R L) : ℤ → Submodule R B.BiHomCochainComplex
  | Int.ofNat n => LinearMap.range (DirectSum.lof R ℕ (fun i ↦ B.BiHomCochain i) n)
  | Int.negSucc _ => ⊥

@[simp]
theorem biHomCochainPiece_ofNat (B : BiHomAlgebra R L) (n : ℕ) :
    B.biHomCochainPiece (n : ℤ) =
      LinearMap.range (DirectSum.lof R ℕ (fun i ↦ B.BiHomCochain i) n) := rfl

@[simp]
theorem biHomCochainPiece_negSucc (B : BiHomAlgebra R L) (n : ℕ) :
    B.biHomCochainPiece (Int.negSucc n) = ⊥ := rfl

theorem lof_mem_biHomCochainPiece (B : BiHomAlgebra R L) (n : ℕ) (f : B.BiHomCochain n) :
    DirectSum.lof R ℕ (fun i ↦ B.BiHomCochain i) n f ∈ B.biHomCochainPiece (n : ℤ) :=
  ⟨f, rfl⟩

/-- Canonical inclusion of `B.BiHomCochain n` into the degree-`n` piece of `B.BiHomCochainComplex`.
-/
noncomputable def lofBiHomPieceInclusion (B : BiHomAlgebra R L) (n : ℕ) :
    B.BiHomCochain n →ₗ[R] B.biHomCochainPiece (n : ℤ) where
  toFun f := ⟨DirectSum.lof R ℕ (fun i ↦ B.BiHomCochain i) n f, ⟨f, rfl⟩⟩
  map_add' _ _ := by ext1; simp only [Submodule.coe_add, map_add]
  map_smul' _ _ := by ext1; simp only [SetLike.val_smul, map_smul, RingHom.id_apply]

/-- Homogeneous decomposition map sending `B.BiHomCochainComplex` into `ℤ`-graded pieces. -/
noncomputable def decomposeBiHomCochain (B : BiHomAlgebra R L) :
    B.BiHomCochainComplex →ₗ[R] ⨁ d : ℤ, B.biHomCochainPiece d :=
  DirectSum.toModule R ℕ (⨁ d : ℤ, B.biHomCochainPiece d) fun n ↦
    (DirectSum.lof R ℤ (fun d ↦ B.biHomCochainPiece d) (n : ℤ)).comp
      (B.lofBiHomPieceInclusion n)

/-- `ℤ`-graded direct-sum decomposition instance for `biHomCochainPiece B`. -/
noncomputable instance instDecompositionBiHomCochainComplex (B : BiHomAlgebra R L) :
    DirectSum.Decomposition B.biHomCochainPiece where
  decompose' := B.decomposeBiHomCochain
  left_inv x := by
    induction x using DirectSum.induction_on with
    | zero =>
      change DirectSum.coeAddMonoidHom B.biHomCochainPiece (B.decomposeBiHomCochain 0) = 0
      rw [LinearMap.map_zero, AddMonoidHom.map_zero]
    | @of n f =>
      rw [← DirectSum.lof_eq_of R ℕ (fun i ↦ B.BiHomCochain i) n f, decomposeBiHomCochain,
        DirectSum.toModule_lof, LinearMap.comp_apply, DirectSum.lof_eq_of,
        DirectSum.coeAddMonoidHom_of]
      rfl
    | add a b ha hb =>
      change DirectSum.coeAddMonoidHom B.biHomCochainPiece (B.decomposeBiHomCochain (a + b)) = _
      rw [LinearMap.map_add, AddMonoidHom.map_add]
      exact congrArg₂ (· + ·) ha hb
  right_inv d := by
    refine DirectSum.induction_on (motive := fun d ↦
        B.decomposeBiHomCochain (DirectSum.coeAddMonoidHom B.biHomCochainPiece d) = d)
      d (by rw [AddMonoidHom.map_zero, LinearMap.map_zero])
      (fun p ⟨y, hy⟩ ↦ ?_) (fun a b ha hb ↦ by rw [AddMonoidHom.map_add, LinearMap.map_add, ha, hb])
    rw [DirectSum.coeAddMonoidHom_of]
    rcases p with n | m
    · obtain ⟨f, rfl⟩ := hy
      rw [decomposeBiHomCochain, DirectSum.toModule_lof, LinearMap.comp_apply]
      rfl
    · have hy0 : y = 0 := hy
      subst hy0
      have hzero : (⟨0, hy⟩ : B.biHomCochainPiece (Int.negSucc m)) = 0 := rfl
      rw [hzero, AddMonoidHom.map_zero, Submodule.coe_zero, LinearMap.map_zero]

/-- Embed an equivariant endomorphism `N : B.BiHomEnd` into degree `1` of
`B.BiHomCochainComplex`. -/
noncomputable def ofBiHomEnd (B : BiHomAlgebra R L) : B.BiHomEnd →ₗ[R] B.BiHomCochainComplex :=
  (DirectSum.lof R ℕ (fun i ↦ B.BiHomCochain i) 1).comp B.biHomCochainOneEquiv.symm.toLinearMap

theorem ofBiHomEnd_mem_piece_one (B : BiHomAlgebra R L) (N : B.BiHomEnd) :
    B.ofBiHomEnd N ∈ B.biHomCochainPiece 1 :=
  B.lof_mem_biHomCochainPiece 1 (B.biHomCochainOneEquiv.symm N)

/-- Transport an `n`-ary alternating map on `L` to `UntwistedLie R L B` via
`UntwistedLie.linearEquiv B`. -/
def toUntwistedAlt (B : BiHomAlgebra R L) (n : ℕ) :
    (L [⋀^Fin n]→ₗ[R] L) ≃ₗ[R] (UntwistedLie R L B [⋀^Fin n]→ₗ[R] UntwistedLie R L B) where
  toFun f := (UntwistedLie.linearEquiv B).symm.toLinearMap.compAlternatingMap
    (f.compLinearMap (UntwistedLie.linearEquiv B).toLinearMap)
  invFun g := (UntwistedLie.linearEquiv B).toLinearMap.compAlternatingMap
    (g.compLinearMap (UntwistedLie.linearEquiv B).symm.toLinearMap)
  left_inv f := by ext v; rfl
  right_inv g := by ext v; rfl
  map_add' _ _ := by ext v; rfl
  map_smul' _ _ := by ext v; rfl

@[simp, grind =]
theorem toUntwistedAlt_apply (B : BiHomAlgebra R L) {n : ℕ} (f : L [⋀^Fin n]→ₗ[R] L)
    (v : Fin n → UntwistedLie R L B) :
    (B.toUntwistedAlt n f v).val = f (fun i ↦ (v i).val) := rfl

@[simp, grind =]
theorem toUntwistedAlt_symm_apply (B : BiHomAlgebra R L) {n : ℕ}
    (g : UntwistedLie R L B [⋀^Fin n]→ₗ[R] UntwistedLie R L B) (v : Fin n → L) :
    (B.toUntwistedAlt n).symm g v = (g (fun i ↦ ⟨v i⟩)).val := rfl

/-- Embed `B.BiHomCochainComplex` into `AlternatingMap.AlternatingCochain R (UntwistedLie R L B)`
as a degree-preserving injective linear map. -/
noncomputable def toUntwistedComplex (B : BiHomAlgebra R L) :
    B.BiHomCochainComplex →ₗ[R] AlternatingMap.AlternatingCochain R (UntwistedLie R L B) :=
  DirectSum.toModule R ℕ (AlternatingMap.AlternatingCochain R (UntwistedLie R L B)) fun n ↦
    (DirectSum.lof R ℕ (fun i ↦ UntwistedLie R L B [⋀^Fin i]→ₗ[R] UntwistedLie R L B) n).comp
      ((B.toUntwistedAlt n).toLinearMap.comp (B.BiHomCochain n).subtype)

@[simp]
theorem toUntwistedComplex_lof (B : BiHomAlgebra R L) (n : ℕ) (f : B.BiHomCochain n) :
    B.toUntwistedComplex (DirectSum.lof R ℕ (fun i ↦ B.BiHomCochain i) n f) =
      DirectSum.lof R ℕ (fun i ↦ UntwistedLie R L B [⋀^Fin i]→ₗ[R] UntwistedLie R L B) n
        (B.toUntwistedAlt n f.1) := by
  simp [toUntwistedComplex]

theorem toUntwistedComplex_apply_degree (B : BiHomAlgebra R L) (x : B.BiHomCochainComplex)
    (n : ℕ) :
    B.toUntwistedComplex x n = B.toUntwistedAlt n (x n).1 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | @of m f =>
    rw [← DirectSum.lof_eq_of R ℕ (fun i ↦ B.BiHomCochain i) m f, toUntwistedComplex_lof,
      DirectSum.lof_eq_of, DirectSum.lof_eq_of]
    by_cases hmn : m = n
    · subst hmn; simp
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmn), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmn)]
      simp
  | add a b ha hb =>
    simp only [map_add, DirectSum.add_apply, Submodule.coe_add, ha, hb]

theorem toUntwistedComplex_injective (B : BiHomAlgebra R L) :
    Function.Injective B.toUntwistedComplex := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  ext n : 1
  have hcomp := B.toUntwistedComplex_apply_degree x n
  rw [hx, DirectSum.zero_apply] at hcomp
  have h0 : (x n).1 = 0 := (B.toUntwistedAlt n).injective (by simpa using hcomp.symm)
  exact Subtype.ext h0

theorem toUntwistedComplex_mem_piece (B : BiHomAlgebra R L) {p : ℤ} {x : B.BiHomCochainComplex}
    (hx : x ∈ B.biHomCochainPiece p) :
    B.toUntwistedComplex x ∈ AlternatingMap.alternatingCochainPiece R (UntwistedLie R L B) p := by
  rcases p with n | m
  · obtain ⟨f, rfl⟩ := hx
    rw [toUntwistedComplex_lof]
    exact AlternatingMap.lof_mem_alternatingCochainPiece R (UntwistedLie R L B) n _
  · have hx0 : x = 0 := hx
    subst hx0
    simp

end EquivariantCochains

/-! ### 2. BiHom–Frölicher–Nijenhuis Bracket and Maurer–Cartan Theory -/

section FrolicherNijenhuisBiHom

variable {R : Type u} [CommRing R] [Invertible (2 : R)]
variable {L : Type v} [AddCommGroup L] [Module R L]
variable (B : BiHomAlgebra R L) [B.IsRegular] [B.IsBiHomLieAlgebra]

private lemma toUntwistedAlt_equivariant_left {n : ℕ} (f : B.BiHomCochain n) :
    let _ : LieRing (UntwistedLie R L B) := B.toLieRing
    let _ : LieAlgebra R (UntwistedLie R L B) := B.toLieAlgebra
    (B.toUntwistedAlt n f.1).compLinearMap (B.leftTwistLieEquiv).toLinearMap =
      (B.leftTwistLieEquiv).toLinearMap.compAlternatingMap (B.toUntwistedAlt n f.1) := by
  let _ : LieRing (UntwistedLie R L B) := B.toLieRing
  let _ : LieAlgebra R (UntwistedLie R L B) := B.toLieAlgebra
  ext v
  exact ((B.mem_biHomCochain_iff).mp f.2).1 (fun i ↦ (v i).val)

private lemma toUntwistedAlt_equivariant_right {n : ℕ} (f : B.BiHomCochain n) :
    let _ : LieRing (UntwistedLie R L B) := B.toLieRing
    let _ : LieAlgebra R (UntwistedLie R L B) := B.toLieAlgebra
    (B.toUntwistedAlt n f.1).compLinearMap (B.rightTwistLieEquiv).toLinearMap =
      (B.rightTwistLieEquiv).toLinearMap.compAlternatingMap (B.toUntwistedAlt n f.1) := by
  let _ : LieRing (UntwistedLie R L B) := B.toLieRing
  let _ : LieAlgebra R (UntwistedLie R L B) := B.toLieAlgebra
  ext v
  exact ((B.mem_biHomCochain_iff).mp f.2).2 (fun i ↦ (v i).val)

/-- Homogeneous degree-`0` **BiHom–Frölicher–Nijenhuis bracket** on equivariant cochains of a
regular multiplicative BiHom-Lie algebra `B` (with `Invertible (2 : R)`), obtained by transporting
`LieAlgebra.fnBracketAt` across `UntwistedLie R L B`. -/
noncomputable def fnBracketAt (k l : ℕ) :
    B.BiHomCochain k →ₗ[R] B.BiHomCochain l →ₗ[R] B.BiHomCochain (k + l) :=
  let _ : LieRing (UntwistedLie R L B) := B.toLieRing
  let _ : LieAlgebra R (UntwistedLie R L B) := B.toLieAlgebra
  { toFun := fun K ↦
      { toFun := fun L' ↦
          ⟨(B.toUntwistedAlt (k + l)).symm
            (LieAlgebra.fnBracketAt R (UntwistedLie R L B) k l
              (B.toUntwistedAlt k K.1) (B.toUntwistedAlt l L'.1)),
            (B.mem_biHomCochain_iff).mpr
              ⟨fun v ↦ by
                have h := congrArg (fun g ↦ (g (fun i ↦ ⟨v i⟩)).val)
                  (LieAlgebra.fnBracketAt_compLinearMap k l (B.leftTwistLieEquiv).toLieHom
                    (B.toUntwistedAlt_equivariant_left K) (B.toUntwistedAlt_equivariant_left L'))
                have harg : (fun i ↦ B.leftTwistLieEquiv ⟨v i⟩) =
                    (fun i ↦ (⟨B.leftTwist (v i)⟩ : UntwistedLie R L B)) := by
                  ext i; rfl
                simpa only [AlternatingMap.compLinearMap_apply, LinearMap.compAlternatingMap_apply,
                  toUntwistedAlt_symm_apply, Function.comp_apply, LieHom.coe_toLinearMap,
                  LieEquiv.coe_toLieHom, leftTwistLieEquiv_apply, harg] using h,
               fun v ↦ by
                have h := congrArg (fun g ↦ (g (fun i ↦ ⟨v i⟩)).val)
                  (LieAlgebra.fnBracketAt_compLinearMap k l (B.rightTwistLieEquiv).toLieHom
                    (B.toUntwistedAlt_equivariant_right K) (B.toUntwistedAlt_equivariant_right L'))
                have harg : (fun i ↦ B.rightTwistLieEquiv ⟨v i⟩) =
                    (fun i ↦ (⟨B.rightTwist (v i)⟩ : UntwistedLie R L B)) := by
                  ext i; rfl
                simpa only [AlternatingMap.compLinearMap_apply, LinearMap.compAlternatingMap_apply,
                  toUntwistedAlt_symm_apply, Function.comp_apply, LieHom.coe_toLinearMap,
                  LieEquiv.coe_toLieHom, rightTwistLieEquiv_apply, harg] using h⟩⟩
        map_add' := fun L₁ L₂ ↦ by
          apply Subtype.ext; ext v; simp
        map_smul' := fun c L' ↦ by
          apply Subtype.ext; ext v; simp }
    map_add' := fun K₁ K₂ ↦ by
      ext L' : 1
      apply Subtype.ext; ext v
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Submodule.coe_add, map_add,
        add_apply]
    map_smul' := fun c K ↦ by
      ext L' : 1
      apply Subtype.ext; ext v
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, SetLike.val_smul, map_smul,
        RingHom.id_apply, smul_apply] }

/-- The total degree-`0` **BiHom–Frölicher–Nijenhuis bracket** on `B.BiHomCochainComplex`. -/
noncomputable def fnBracket :
    B.BiHomCochainComplex →ₗ[R] B.BiHomCochainComplex →ₗ[R] B.BiHomCochainComplex :=
  DirectSum.toModule R ℕ (B.BiHomCochainComplex →ₗ[R] B.BiHomCochainComplex) fun k ↦
    { toFun := fun K ↦ DirectSum.toModule R ℕ B.BiHomCochainComplex fun l ↦
        (DirectSum.lof R ℕ (fun i ↦ B.BiHomCochain i) (k + l)).comp (B.fnBracketAt k l K)
      map_add' := fun K₁ K₂ ↦ by
        apply DirectSum.linearMap_ext R; intro l; ext L'; simp
      map_smul' := fun c K ↦ by
        apply DirectSum.linearMap_ext R; intro l; ext L'; simp }

@[simp]
theorem fnBracket_lof_lof (k l : ℕ) (K : B.BiHomCochain k) (L' : B.BiHomCochain l) :
    B.fnBracket
        (DirectSum.lof R ℕ (fun i ↦ B.BiHomCochain i) k K)
        (DirectSum.lof R ℕ (fun i ↦ B.BiHomCochain i) l L') =
      DirectSum.lof R ℕ (fun i ↦ B.BiHomCochain i) (k + l) (B.fnBracketAt k l K L') := by
  rw [fnBracket, DirectSum.toModule_lof]
  simp

/-- `B.toUntwistedComplex` intertwines `B.fnBracket` with `LieAlgebra.fnBracket` on
`UntwistedLie R L B`. -/
theorem toUntwistedComplex_fnBracket (x y : B.BiHomCochainComplex) :
    @LieAlgebra.fnBracket R (UntwistedLie R L B) _ B.toLieRing B.toLieAlgebra
        (B.toUntwistedComplex x) (B.toUntwistedComplex y) =
      B.toUntwistedComplex (B.fnBracket x y) := by
  let _ : LieRing (UntwistedLie R L B) := B.toLieRing
  let _ : LieAlgebra R (UntwistedLie R L B) := B.toLieAlgebra
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
  | @of k K =>
    rw [← DirectSum.lof_eq_of R ℕ (fun i ↦ B.BiHomCochain i) k K]
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, hy₁, hy₂]
    | @of l L' =>
      rw [← DirectSum.lof_eq_of R ℕ (fun i ↦ B.BiHomCochain i) l L', fnBracket_lof_lof,
        toUntwistedComplex_lof, toUntwistedComplex_lof, toUntwistedComplex_lof,
        LieAlgebra.fnBracket_lof_lof]
      congr 1

/-- **BiHom–Frölicher–Nijenhuis Graded Lie Algebra Theorem**:
`(B.BiHomCochainComplex, B.fnBracket)` is a degree-`0` graded Lie algebra for every regular
multiplicative BiHom-Lie algebra `B` over a commutative ring `R` with `Invertible (2 : R)`. -/
theorem isGradedLieAlgebra_fnBracket :
    TauCeti.IsGradedLieAlgebra B.biHomCochainPiece 0 B.fnBracket := by
  let _ : LieRing (UntwistedLie R L B) := B.toLieRing
  let _ : LieAlgebra R (UntwistedLie R L B) := B.toLieAlgebra
  have hLie := LieAlgebra.isGradedLieAlgebra_fnBracket (R := R) (g := UntwistedLie R L B)
  refine ⟨?_, ?_, ?_⟩
  · intro p q x y hx hy
    rcases p with p | m
    · obtain ⟨K, rfl⟩ := hx
      rcases q with q | n
      · obtain ⟨L', rfl⟩ := hy
        rw [fnBracket_lof_lof]
        have hdeg : Int.ofNat p + Int.ofNat q + (0 : ℤ) = ((p + q : ℕ) : ℤ) := by
          change (p : ℤ) + (q : ℤ) + 0 = _; omega
        rw [hdeg]
        exact B.lof_mem_biHomCochainPiece (p + q) (B.fnBracketAt p q K L')
      · have hy0 : y = 0 := hy; subst hy0; simp
    · have hx0 : x = 0 := hx; subst hx0; simp
  · intro p q x y hx hy
    apply B.toUntwistedComplex_injective
    rw [← toUntwistedComplex_fnBracket, map_neg, LinearMap.map_smul_of_tower,
      ← toUntwistedComplex_fnBracket]
    exact hLie.skew (B.toUntwistedComplex_mem_piece hx) (B.toUntwistedComplex_mem_piece hy)
  · intro p q r x y z hx hy hz
    apply B.toUntwistedComplex_injective
    rw [← toUntwistedComplex_fnBracket, ← toUntwistedComplex_fnBracket, map_add,
      LinearMap.map_smul_of_tower, ← toUntwistedComplex_fnBracket, ← toUntwistedComplex_fnBracket,
      ← toUntwistedComplex_fnBracket, ← toUntwistedComplex_fnBracket]
    exact hLie.jacobi (B.toUntwistedComplex_mem_piece hx) (B.toUntwistedComplex_mem_piece hy)
      (B.toUntwistedComplex_mem_piece hz)

/-- Viewing `(B.BiHomCochainComplex, B.fnBracket)` as a DG Lie algebra with zero differential. -/
theorem isDGLieAlgebra_fnBracket_zero :
    TauCeti.IsDGLieAlgebra B.biHomCochainPiece 0 B.fnBracket 0 where
  __ := B.isGradedLieAlgebra_fnBracket
  map_mem _ _ _ := Submodule.zero_mem _
  sq_zero _ := rfl
  leibniz _ _ := by simp

/-- Explicit evaluation of `[N, N]_{FN}(x, y)` on `L` via the untwisted bracket
`B.untwistBracket`. -/
theorem fnBracketAt_one_one_apply (N : B.BiHomEnd) (x y : L) :
    (B.fnBracketAt 1 1 (B.biHomCochainOneEquiv.symm N) (B.biHomCochainOneEquiv.symm N)).1 ![x, y] =
      2 • (B.untwistBracket (N.1 x) (N.1 y) -
        N.1 (B.untwistBracket (N.1 x) y + B.untwistBracket x (N.1 y) -
          N.1 (B.untwistBracket x y))) := by
  let _ : LieRing (UntwistedLie R L B) := B.toLieRing
  let _ : LieAlgebra R (UntwistedLie R L B) := B.toLieAlgebra
  have h := congrArg UntwistedLie.val (LieAlgebra.fnBracketAt_one_one_apply
    (R := R) (g := UntwistedLie R L B)
    (B.toUntwistedAlt 1 (B.biHomCochainOneEquiv.symm N).1) ⟨x⟩ ⟨y⟩)
  have hpair : (fun i : Fin 2 ↦ (⟨![x, y] i⟩ : UntwistedLie R L B)) = ![⟨x⟩, ⟨y⟩] := by
    ext i; fin_cases i <;> rfl
  have hlhs : (B.fnBracketAt 1 1 (B.biHomCochainOneEquiv.symm N)
        (B.biHomCochainOneEquiv.symm N)).1 ![x, y] =
      (LieAlgebra.fnBracketAt R (UntwistedLie R L B) 1 1
        (B.toUntwistedAlt 1 (B.biHomCochainOneEquiv.symm N).1)
        (B.toUntwistedAlt 1 (B.biHomCochainOneEquiv.symm N).1)
        (fun i ↦ ⟨![x, y] i⟩)).val := rfl
  rw [hlhs, hpair, h]
  rfl

omit [Invertible (2 : R)] [B.IsBiHomLieAlgebra] in
/-- An equivariant endomorphism `N ∈ B.BiHomEnd` is a Nijenhuis operator on `B` if and only if it
satisfies the Nijenhuis torsion identity for `B.untwistBracket`. -/
theorem isNijenhuis_iff_untwistBracket (N : B.BiHomEnd) :
    B.IsNijenhuis N.1 ↔
      ∀ u v : L, B.untwistBracket (N.1 u) (N.1 v) =
        N.1 (B.untwistBracket (N.1 u) v + B.untwistBracket u (N.1 v) -
          N.1 (B.untwistBracket u v)) := by
  have hL : ∀ x : L, N.1 (B.leftTwist x) = B.leftTwist (N.1 x) :=
    ((B.mem_biHomEnd_iff).mp N.2).1
  have hR : ∀ x : L, N.1 (B.rightTwist x) = B.rightTwist (N.1 x) :=
    ((B.mem_biHomEnd_iff).mp N.2).2
  have hLi : ∀ u : L, N.1 (B.equivLeft.symm u) = B.equivLeft.symm (N.1 u) := fun u ↦ by
    apply B.equivLeft.injective
    simp only [equivLeft_apply, leftTwist_equivLeft_symm, ← hL]
  have hRi : ∀ v : L, N.1 (B.equivRight.symm v) = B.equivRight.symm (N.1 v) := fun v ↦ by
    apply B.equivRight.injective
    simp only [equivRight_apply, rightTwist_equivRight_symm, ← hR]
  constructor
  · intro hN u v
    simp only [untwistBracket_apply, ← hLi, ← hRi]
    exact hN.nijenhuis_eq (B.equivLeft.symm u) (B.equivRight.symm v)
  · intro hunt
    refine ⟨hL, hR, fun x y ↦ ?_⟩
    have h := hunt (B.leftTwist x) (B.rightTwist y)
    simp only [untwistBracket_apply, hL, hR, equivLeft_symm_leftTwist,
      equivRight_symm_rightTwist] at h
    exact h

/-- **Maurer–Cartan Characterization of BiHom-Lie Nijenhuis Operators**: for any equivariant
endomorphism `N ∈ B.BiHomEnd`, `[N, N]_{FN} = 0` in `B.BiHomCochainComplex` if and only if
`B.IsNijenhuis N`. -/
theorem fnBracket_self_one_eq_zero_iff (N : B.BiHomEnd) :
    B.fnBracket (B.ofBiHomEnd N) (B.ofBiHomEnd N) = 0 ↔ B.IsNijenhuis N.1 := by
  rw [ofBiHomEnd, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, fnBracket_lof_lof,
    B.isNijenhuis_iff_untwistBracket N]
  have hzero : DirectSum.lof R ℕ (fun i ↦ B.BiHomCochain i) 2
        (B.fnBracketAt 1 1 (B.biHomCochainOneEquiv.symm N) (B.biHomCochainOneEquiv.symm N)) = 0 ↔
      B.fnBracketAt 1 1 (B.biHomCochainOneEquiv.symm N) (B.biHomCochainOneEquiv.symm N) = 0 := by
    constructor
    · intro h
      have h' : DirectSum.of (fun i ↦ B.BiHomCochain i) 2
            (B.fnBracketAt 1 1 (B.biHomCochainOneEquiv.symm N) (B.biHomCochainOneEquiv.symm N)) =
          DirectSum.of (fun i ↦ B.BiHomCochain i) 2 0 := by
        simpa [DirectSum.lof_eq_of] using h
      exact DirectSum.of_injective 2 h'
    · intro h; rw [h, map_zero]
  rw [hzero]
  constructor
  · intro h u v
    have huv := congrArg (fun f : B.BiHomCochain 2 ↦ f.1 ![u, v]) h
    rw [B.fnBracketAt_one_one_apply N u v, Submodule.coe_zero, zero_apply] at huv
    have h2 : (2 : R) • (B.untwistBracket (N.1 u) (N.1 v) -
        N.1 (B.untwistBracket (N.1 u) v + B.untwistBracket u (N.1 v) -
          N.1 (B.untwistBracket u v))) = 0 := by
      simpa only [← Nat.cast_smul_eq_nsmul R 2, Nat.cast_ofNat] using huv
    have hsub : B.untwistBracket (N.1 u) (N.1 v) -
        N.1 (B.untwistBracket (N.1 u) v + B.untwistBracket u (N.1 v) -
          N.1 (B.untwistBracket u v)) = 0 := by
      simpa [smul_smul] using congrArg (⅟(2 : R) • ·) h2
    exact sub_eq_zero.mp hsub
  · intro hunt
    apply Subtype.ext
    ext v
    have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
    rw [← hv, B.fnBracketAt_one_one_apply N (v 0) (v 1), hunt (v 0) (v 1), sub_self, smul_zero]
    rfl

/-- An equivariant endomorphism `N ∈ B.BiHomEnd` is a shifted Maurer–Cartan element of
`(B.BiHomCochainComplex, B.biHomCochainPiece, 0, B.fnBracket, 0)` if and only if
`B.IsNijenhuis N`. -/
theorem isShiftedMaurerCartan_iff_isNijenhuis (N : B.BiHomEnd) :
    TauCeti.IsShiftedMaurerCartan B.biHomCochainPiece 0 B.fnBracket 0 (B.ofBiHomEnd N) ↔
      B.IsNijenhuis N.1 := by
  rw [TauCeti.isShiftedMaurerCartan_iff, TauCeti.shiftedMCCurvature_zero_differential,
    sub_zero, ← B.fnBracket_self_one_eq_zero_iff N]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨B.ofBiHomEnd_mem_piece_one N, by rw [h, smul_zero]⟩⟩
  simpa [smul_smul] using congrArg ((2 : R) • ·) h

/-! ### 3. Nijenhuis Differential Graded Lie Algebra and Cohomology -/

/-- The **Nijenhuis differential** `d_N := [N, -]_{FN}` on `B.BiHomCochainComplex` associated to
an equivariant endomorphism `N : B.BiHomEnd`. -/
noncomputable def nijenhuisDiff (N : B.BiHomEnd) :
    B.BiHomCochainComplex →ₗ[R] B.BiHomCochainComplex :=
  TauCeti.shiftedTwistDiff B.fnBracket 0 (B.ofBiHomEnd N)

@[simp, grind =]
theorem nijenhuisDiff_apply (N : B.BiHomEnd) (f : B.BiHomCochainComplex) :
    B.nijenhuisDiff N f = B.fnBracket (B.ofBiHomEnd N) f := by
  rw [nijenhuisDiff, TauCeti.shiftedTwistDiff_apply, LinearMap.zero_apply, zero_add]

/-- Every Nijenhuis operator `N ∈ B.BiHomEnd` equips `B.BiHomCochainComplex` with a degree-`0`
differential graded Lie algebra structure (`TauCeti.IsDGLieAlgebra`) with differential
`d_N = [N, -]_{FN}`. -/
theorem isDGLieAlgebra_nijenhuisDiff {N : B.BiHomEnd} (hN : B.IsNijenhuis N.1) :
    TauCeti.IsDGLieAlgebra B.biHomCochainPiece 0 B.fnBracket (B.nijenhuisDiff N) :=
  ((B.isShiftedMaurerCartan_iff_isNijenhuis N).mpr hN).isDGLieAlgebra_twisted
    B.isDGLieAlgebra_fnBracket_zero

/-- The Nijenhuis coboundary operator squares to zero: `d_N (d_N f) = 0`. -/
theorem nijenhuisDiff_sq_zero {N : B.BiHomEnd} (hN : B.IsNijenhuis N.1)
    (f : B.BiHomCochainComplex) :
    B.nijenhuisDiff N (B.nijenhuisDiff N f) = 0 :=
  (B.isDGLieAlgebra_nijenhuisDiff hN).sq_zero f

/-- The Nijenhuis differential raises cochain degree by `1`: for `f ∈ B.biHomCochainPiece p`,
`d_N f ∈ B.biHomCochainPiece (p + 1)`. -/
theorem nijenhuisDiff_mem {N : B.BiHomEnd} (hN : B.IsNijenhuis N.1) {p : ℤ}
    {f : B.BiHomCochainComplex} (hf : f ∈ B.biHomCochainPiece p) :
    B.nijenhuisDiff N f ∈ B.biHomCochainPiece (p + 1) :=
  (B.isDGLieAlgebra_nijenhuisDiff hN).map_mem hf

/-- The **Nijenhuis cohomology** `R`-module `H^*_N(B, B) := ker d_N ⧸ range d_N` associated to a
Nijenhuis operator `N` on a regular multiplicative BiHom-Lie algebra `B`. -/
abbrev NijenhuisCohomology {N : B.BiHomEnd} (hN : B.IsNijenhuis N.1) : Type _ :=
  (B.isDGLieAlgebra_nijenhuisDiff hN).Cohomology

/-- The cohomology class in `B.NijenhuisCohomology hN` represented by a `d_N`-cocycle. -/
noncomputable def nijenhuisCohomologyMk {N : B.BiHomEnd} (hN : B.IsNijenhuis N.1)
    (z : (B.isDGLieAlgebra_nijenhuisDiff hN).cycles) : B.NijenhuisCohomology hN :=
  (B.isDGLieAlgebra_nijenhuisDiff hN).cohomologyMk z

@[simp]
theorem nijenhuisCohomologyMk_eq_zero_iff {N : B.BiHomEnd} (hN : B.IsNijenhuis N.1)
    {z : (B.isDGLieAlgebra_nijenhuisDiff hN).cycles} :
    B.nijenhuisCohomologyMk hN z = 0 ↔ (z : B.BiHomCochainComplex) ∈ LinearMap.range
      (B.nijenhuisDiff N) :=
  (B.isDGLieAlgebra_nijenhuisDiff hN).cohomologyMk_eq_zero_iff

end FrolicherNijenhuisBiHom

/-! ### 4. Nontrivial Separation Witnesses -/

section SeparationWitnesses

private def witnessL1 : BiHomAlgebra ℚ (Fin 3 → ℚ) :=
  simple3DL1 (K := ℚ) 2 3

private lemma isBiHomLieAlgebra_witnessL1 : witnessL1.IsBiHomLieAlgebra :=
  isBiHomLieAlgebra_simple3DL1 (K := ℚ) (by norm_num) (by norm_num)

private lemma isRegular_witnessL1 : witnessL1.IsRegular :=
  isRegular_simple3DL1 (K := ℚ) (a := 2) (b := 3) (by norm_num) (by norm_num)

private def witnessGoodMap : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun x := ![x 0, x 1, 2 * x 2]
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' c x := by ext i; fin_cases i <;> simp; ring

private def witnessBadMap : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun x := ![x 0, 2 * x 1, 3 * x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

private def witnessGoodEnd : witnessL1.BiHomEnd :=
  ⟨witnessGoodMap,
    (witnessL1.mem_biHomEnd_iff).mpr
      ⟨fun x ↦ by ext i; fin_cases i <;> simp [witnessL1, witnessGoodMap],
       fun x ↦ by ext i; fin_cases i <;> simp [witnessL1, witnessGoodMap]; ring⟩⟩

private def witnessBadEnd : witnessL1.BiHomEnd :=
  ⟨witnessBadMap,
    (witnessL1.mem_biHomEnd_iff).mpr
      ⟨fun x ↦ by ext i; fin_cases i <;> simp [witnessL1, witnessBadMap]; ring,
       fun x ↦ by ext i; fin_cases i <;> simp [witnessL1, witnessBadMap]; ring⟩⟩

private lemma isNijenhuis_witnessGoodEnd : witnessL1.IsNijenhuis witnessGoodEnd.1 := by
  refine ⟨((witnessL1.mem_biHomEnd_iff).mp witnessGoodEnd.2).1,
    ((witnessL1.mem_biHomEnd_iff).mp witnessGoodEnd.2).2, fun x y ↦ ?_⟩
  ext i
  fin_cases i <;> simp [witnessL1, witnessGoodEnd, witnessGoodMap] <;> ring

private lemma not_isNijenhuis_witnessBadEnd : ¬ witnessL1.IsNijenhuis witnessBadEnd.1 := by
  intro hN
  have h := congrArg (· 0) (hN.nijenhuis_eq ![0, 1, 0] ![0, 0, 1])
  simp [witnessL1, witnessBadEnd, witnessBadMap] at h
  norm_num at h

/-- Nontrivial separation witness on the simple regular `3`-dimensional BiHom-Lie algebra
`simple3DL1 (2 : ℚ) 3`: exhibits a non-scalar equivariant Maurer–Cartan / Nijenhuis operator
`N₁ = diag(1, 1, 2)` (with `[N₁, N₁]_{FN} = 0` and `d_{N₁}² = 0`) and a non-Nijenhuis equivariant
operator `N₂ = diag(1, 2, 3)` (with `[N₂, N₂]_{FN} ≠ 0`), proving non-vacuity of the graded Lie
bracket, Maurer–Cartan characterization, and Nijenhuis DG Lie complex. -/
theorem exists_nontrivial_fn_mc_and_non_mc_witness :
    let : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
    ∃ (B : BiHomAlgebra ℚ (Fin 3 → ℚ)) (_ : B.IsBiHomLieAlgebra) (_ : B.IsRegular)
      (N₁ N₂ : B.BiHomEnd),
        (∀ c : ℚ, N₁.1 ≠ c • LinearMap.id) ∧
        B.IsNijenhuis N₁.1 ∧
        TauCeti.IsShiftedMaurerCartan B.biHomCochainPiece 0 B.fnBracket 0 (B.ofBiHomEnd N₁) ∧
        B.fnBracket (B.ofBiHomEnd N₁) (B.ofBiHomEnd N₁) = 0 ∧
        (∀ f, B.nijenhuisDiff N₁ (B.nijenhuisDiff N₁ f) = 0) ∧
        ¬ B.IsNijenhuis N₂.1 ∧
        B.fnBracket (B.ofBiHomEnd N₂) (B.ofBiHomEnd N₂) ≠ 0 := by
  let : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  have _ : witnessL1.IsBiHomLieAlgebra := isBiHomLieAlgebra_witnessL1
  have _ : witnessL1.IsRegular := isRegular_witnessL1
  refine ⟨witnessL1, isBiHomLieAlgebra_witnessL1, isRegular_witnessL1,
    witnessGoodEnd, witnessBadEnd, ?_, isNijenhuis_witnessGoodEnd,
    (witnessL1.isShiftedMaurerCartan_iff_isNijenhuis witnessGoodEnd).mpr isNijenhuis_witnessGoodEnd,
    (witnessL1.fnBracket_self_one_eq_zero_iff witnessGoodEnd).mpr isNijenhuis_witnessGoodEnd,
    fun f ↦ witnessL1.nijenhuisDiff_sq_zero isNijenhuis_witnessGoodEnd f,
    not_isNijenhuis_witnessBadEnd,
    fun h ↦ not_isNijenhuis_witnessBadEnd
      ((witnessL1.fnBracket_self_one_eq_zero_iff witnessBadEnd).mp h)⟩
  intro c hc
  have h0 := congrArg (fun f : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) ↦ f ![1, 0, 0] 0) hc
  have h2 := congrArg (fun f : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) ↦ f ![0, 0, 1] 2) hc
  simp [witnessGoodEnd, witnessGoodMap] at h0 h2
  linarith

end SeparationWitnesses

end PaperLib.BiHomAlgebra
