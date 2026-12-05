module

public import PaperLib.AlgebraicTopology.Spectra.ChainSpectrum

/-!
# Functorial Stemwise $\Omega$-Fibrant Replacement of Sequential Chain Spectra

Over a commutative ring `R`, every Bousfield–Friedlander sequential chain spectrum
`X : ChainSpectrum R` admits a functorial stemwise $\Omega$-fibrant replacement
`X.fibrantReplacement` constructed by taking sequential `Module.DirectLimit` colimits along the
stemwise chain bonding maps `X_{r, (k - n) + r} →ₗ[R] X_{r+1, (k - n) + (r + 1)}`, together with a
natural colimit-insertion morphism `X.toFibrantReplacement : X ⟶ X.fibrantReplacement` that is
unconditionally a stable weak equivalence. Over any nontrivial commutative ring `R`, truncating
`constChainSpectrum R` at level `0` yields a non-$\Omega$-fibrant chain spectrum separated from its
$\Omega$-fibrant replacement by a non-isomorphic stable weak equivalence.

## Main declarations

- `AlgebraicTopology.ChainSpectrum.stemChainStep`, `stemChainModule`, `stemChainOf`,
  `stemChainDiff`, `stemChainModuleCongr`, `fibrantLevelComplex`: stemwise direct-limit `R`-modules,
  induced differentials, stem congruence isomorphisms, and level complexes `(X^{\mathrm{fib}})_n`.
- `AlgebraicTopology.ChainSpectrum.fibrantReplacement`,
  `instIsIsoFibrantReplacementBondingMap`, `instIsOmegaFibrantFibrantReplacement`: stemwise
  $\Omega$-fibrant replacement `X^{\mathrm{fib}}` and its bonding-isomorphism and `IsOmegaFibrant`
  instances.
- `AlgebraicTopology.ChainSpectrum.fibrantReplacementMap`, `fibrantReplacementFunctor`: functorial
  action of stemwise $\Omega$-fibrant replacement `ChainSpectrum R ⥤ ChainSpectrum R`.
- `AlgebraicTopology.ChainSpectrum.toFibrantReplacementApp`, `toFibrantReplacement`,
  `toFibrantReplacementNatTrans`, `stableWeakEquivalences_toFibrantReplacement`: natural
  colimit-insertion morphism $\eta_X : X \to X^{\mathrm{fib}}$ and unconditional proof that
  $\eta_X$ is a stable weak equivalence.
- `AlgebraicTopology.ChainSpectrum.positiveLevelTruncatedConst`,
  `not_isOmegaFibrant_positiveLevelTruncatedConst_and_fibrantReplacement`: finite-level truncation
  of `constChainSpectrum R` and `[Nontrivial R]` separation witness from its replacement.
-/

@[expose] public section
open CategoryTheory Category
open HomologicalComplex hiding homologyIsoSc'
open PaperLib.AlgebraicTopology PaperLib.AlgebraicTopology.ChainSpectrum
universe u

namespace AlgebraicTopology.ChainSpectrum
section FibrantReplacement
variable {R : Type u} [CommRing R]

/-- The stem-`s` single-step bonding map `X_{r, s+r} →ₗ[R] X_{r+1, s+↑(r+1)}` on chain modules. -/
def stemChainStep (X : ChainSpectrum.{u} R) (s : ℤ) (r : ℕ) :
    ↥((X.level r).X (s + r)) →ₗ[R] ↥((X.level (r + 1)).X (s + ↑(r + 1))) :=
  (X.bondingMap r (s + r) ≫
    ((X.level (r + 1)).XIsoOfEq (by omega : s + ↑r + 1 = s + ↑(r + 1))).hom).hom

/-- Definition of `stemChainStep X s r` via `X.bondingMap` and `XIsoOfEq`. -/
theorem stemChainStep_def (X : ChainSpectrum.{u} R) (s : ℤ) (r : ℕ) :
    stemChainStep X s r = (X.bondingMap r (s + r) ≫
      ((X.level (r + 1)).XIsoOfEq (by omega : s + ↑r + 1 = s + ↑(r + 1))).hom).hom := rfl

/-- The `s`-th stem direct limit `R`-module `\varinjlim_{r \in \mathbb{N}} X_{r, s+r}`. -/
def stemChainModule (X : ChainSpectrum.{u} R) (s : ℤ) : Type u :=
  Module.DirectLimit (fun r : ℕ ↦ ↥((X.level r).X (s + r)))
    (stepLinearSystem (stemChainStep X s))

/-- Definition of `stemChainModule X s` via `Module.DirectLimit`. -/
theorem stemChainModule_def (X : ChainSpectrum.{u} R) (s : ℤ) :
    stemChainModule X s = Module.DirectLimit (fun r : ℕ ↦ ↥((X.level r).X (s + r)))
      (stepLinearSystem (stemChainStep X s)) := rfl

/-- Abelian group structure on `stemChainModule X s`. -/
noncomputable instance instAddCommGroupStemChainModule (X : ChainSpectrum.{u} R) (s : ℤ) :
    AddCommGroup (stemChainModule X s) :=
  inferInstanceAs <| AddCommGroup (Module.DirectLimit (fun r : ℕ ↦ ↥((X.level r).X (s + r)))
    (stepLinearSystem (stemChainStep X s)))

/-- `R`-module structure on `stemChainModule X s`. -/
noncomputable instance instModuleStemChainModule (X : ChainSpectrum.{u} R) (s : ℤ) :
    Module R (stemChainModule X s) :=
  inferInstanceAs <| Module R (Module.DirectLimit (fun r : ℕ ↦ ↥((X.level r).X (s + r)))
    (stepLinearSystem (stemChainStep X s)))

/-- Colimit insertion `X_{r, s+r} →ₗ[R] stemChainModule X s` at stage `r : ℕ`. -/
noncomputable def stemChainOf (X : ChainSpectrum.{u} R) (s : ℤ) (r : ℕ) :
    ↥((X.level r).X (s + r)) →ₗ[R] stemChainModule X s :=
  Module.DirectLimit.of R ℕ (fun m : ℕ ↦ ↥((X.level m).X (s + m)))
    (stepLinearSystem (stemChainStep X s)) r

/-- Definition of `stemChainOf X s r` as `Module.DirectLimit.of`. -/
theorem stemChainOf_def (X : ChainSpectrum.{u} R) (s : ℤ) (r : ℕ) :
    stemChainOf X s r = Module.DirectLimit.of R ℕ (fun m : ℕ ↦ ↥((X.level m).X (s + m)))
      (stepLinearSystem (stemChainStep X s)) r := rfl

private theorem stemDiff_intertwine (X : ChainSpectrum.{u} R) (s t : ℤ) (hst : s = t + 1) (r : ℕ) :
    (((X.level (r + 1)).d (s + ↑(r + 1)) (t + ↑(r + 1))).hom).comp (stemChainStep X s r) =
      (stemChainStep X t r).comp (((X.level r).d (s + r) (t + r)).hom) := by
  subst hst
  have hd : ((X.level (r + 1)).XIsoOfEq (by omega : t + 1 + ↑r + 1 = t + 1 + ↑(r + 1))).hom ≫
      (X.level (r + 1)).d (t + 1 + ↑(r + 1)) (t + ↑(r + 1)) =
      (X.level (r + 1)).d (t + 1 + ↑r + 1) (t + ↑r + 1) ≫
        ((X.level (r + 1)).XIsoOfEq (by omega : t + ↑r + 1 = t + ↑(r + 1))).hom := by simp
  have hcd : (X.level r).d (t + 1 + ↑r) (t + ↑r) ≫ X.bondingMap r (t + ↑r) =
      X.bondingMap r (t + 1 + ↑r) ≫ (X.level (r + 1)).d (t + 1 + ↑r + 1) (t + ↑r + 1) := by
    rw [show t + 1 + (r : ℤ) = (t + r) + 1 by omega]; exact X.comm_d_add_one r (t + r)
  have hmor : (X.bondingMap r (t + 1 + ↑r) ≫ ((X.level (r + 1)).XIsoOfEq
        (by omega : t + 1 + ↑r + 1 = t + 1 + ↑(r + 1))).hom) ≫
        (X.level (r + 1)).d (t + 1 + ↑(r + 1)) (t + ↑(r + 1)) =
      (X.level r).d (t + 1 + ↑r) (t + ↑r) ≫ (X.bondingMap r (t + ↑r) ≫
        ((X.level (r + 1)).XIsoOfEq (by omega : t + ↑r + 1 = t + ↑(r + 1))).hom) := by
    rw [assoc, hd, ← assoc, ← hcd, assoc]
  ext x; exact congr($(hmor).hom x)

/-- Directed-system compatibility of levelwise differentials with `stemChainStep`. -/
theorem stemDiff_intertwine_system (X : ChainSpectrum.{u} R) (s t : ℤ) (hst : s = t + 1) :
    ∀ i j (hij : i ≤ j),
      (((X.level j).d (s + j) (t + j)).hom).comp (stepLinearSystem (stemChainStep X s) i j hij) =
        (stepLinearSystem (stemChainStep X t) i j hij).comp
          (((X.level i).d (s + i) (t + i)).hom) :=
  intertwine_stepLinearSystem (fun r ↦ ((X.level r).d (s + r) (t + r)).hom)
    (stemDiff_intertwine X s t hst)

/-- Induced differential `stemChainModule X s ⟶ stemChainModule X t` when `s = t + 1`, else `0`.
-/
noncomputable def stemChainDiff (X : ChainSpectrum.{u} R) (s t : ℤ) :
    ModuleCat.of R (stemChainModule X s) ⟶ ModuleCat.of R (stemChainModule X t) :=
  if hst : s = t + 1 then
    ModuleCat.ofHom <| Module.DirectLimit.map (fun r : ℕ ↦ ((X.level r).d (s + r) (t + r)).hom)
      (stemDiff_intertwine_system X s t hst)
  else 0

/-- Definition of `stemChainDiff X s t` via `Module.DirectLimit.map`. -/
theorem stemChainDiff_def (X : ChainSpectrum.{u} R) (s t : ℤ) :
    stemChainDiff X s t = if hst : s = t + 1 then
      ModuleCat.ofHom <| Module.DirectLimit.map (fun r : ℕ ↦ ((X.level r).d (s + r) (t + r)).hom)
        (stemDiff_intertwine_system X s t hst)
    else 0 := rfl

/-- When `s = t + 1`, `stemChainDiff X s t` acts on stage-$r$ generators via `(X.level r).d`. -/
@[simp, grind =] theorem stemChainDiff_of_eq (X : ChainSpectrum.{u} R) {s t : ℤ} (hst : s = t + 1)
    (r : ℕ) (x : ↥((X.level r).X (s + r))) :
    (stemChainDiff X s t).hom (stemChainOf X s r x) =
      stemChainOf X t r (((X.level r).d (s + r) (t + r)).hom x) := by
  dsimp [stemChainDiff]; rw [dite_eq_left_of_eq_true (eq_true hst)]
  exact Module.DirectLimit.map_apply_of _ (stemDiff_intertwine_system X s t hst) x

/-- The `n`-th level chain complex `(X^{\mathrm{fib}})_n` of the stemwise fibrant replacement. -/
noncomputable def fibrantLevelComplex (X : ChainSpectrum.{u} R) (n : ℕ) :
    ChainComplex (ModuleCat.{u} R) ℤ where
  X k := ModuleCat.of R (stemChainModule X (k - n))
  d i j := stemChainDiff X (i - n) (j - n)
  shape i j hij := by
    have hne : i - (n : ℤ) ≠ (j - n) + 1 := fun h ↦ hij (show j + 1 = i by omega)
    dsimp [stemChainDiff]; exact dite_eq_right_of_eq_false (eq_false hne)
  d_comp_d' i j k hij hjk := by
    have hij' : i - (n : ℤ) = (j - n) + 1 := by change j + 1 = i at hij; omega
    have hjk' : j - (n : ℤ) = (k - n) + 1 := by change k + 1 = j at hjk; omega
    apply ModuleCat.hom_ext; apply Module.DirectLimit.hom_ext; intro r; ext x
    change (stemChainDiff X (j - n) (k - n)).hom
      ((stemChainDiff X (i - n) (j - n)).hom (stemChainOf X (i - n) r x)) = 0
    rw [stemChainDiff_of_eq X hij', stemChainDiff_of_eq X hjk']
    have hd2 : ((X.level r).d ((j - n) + r) ((k - n) + r)).hom
        (((X.level r).d ((i - n) + r) ((j - n) + r)).hom x) = 0 := by
      change (((X.level r).d ((i - n) + r) ((j - n) + r) ≫
        (X.level r).d ((j - n) + r) ((k - n) + r)).hom) x = 0
      rw [(X.level r).d_comp_d]; rfl
    rw [hd2, map_zero]

/-- The degree-`k` module of `fibrantLevelComplex X n` is `stemChainModule X (k - n)`. -/
@[simp, grind =] theorem fibrantLevelComplex_X (X : ChainSpectrum.{u} R) (n : ℕ) (k : ℤ) :
    (fibrantLevelComplex X n).X k = ModuleCat.of R (stemChainModule X (k - n)) := rfl

/-- The differential of `fibrantLevelComplex X n` from `i` to `j` is
`stemChainDiff X (i - n) (j - n)`. -/
@[simp, grind =] theorem fibrantLevelComplex_d (X : ChainSpectrum.{u} R) (n : ℕ) (i j : ℤ) :
    (fibrantLevelComplex X n).d i j = stemChainDiff X (i - n) (j - n) := rfl

/-- Directed-system compatibility of `XIsoOfEq` with `stemChainStep` across equal stems. -/
theorem stemCongr_intertwine_system (X : ChainSpectrum.{u} R) {s s' : ℤ} (h : s = s') :
    ∀ i j (hij : i ≤ j),
      (((X.level j).XIsoOfEq (by omega : s + j = s' + j)).toLinearEquiv.toLinearMap).comp
        (stepLinearSystem (stemChainStep X s) i j hij) =
      (stepLinearSystem (stemChainStep X s') i j hij).comp
        (((X.level i).XIsoOfEq (by omega : s + i = s' + i)).toLinearEquiv.toLinearMap) :=
  intertwine_stepLinearSystem
    (fun r ↦ ((X.level r).XIsoOfEq (by omega : s + r = s' + r)).toLinearEquiv.toLinearMap)
    fun r ↦ by subst h; ext x; simp [stemChainStep]

/-- Canonical `R`-linear isomorphism `stemChainModule X s ≃ₗ[R] stemChainModule X s'`. -/
noncomputable def stemChainModuleCongr (X : ChainSpectrum.{u} R) {s s' : ℤ} (h : s = s') :
    stemChainModule X s ≃ₗ[R] stemChainModule X s' :=
  Module.DirectLimit.congr
    (fun r : ℕ ↦ ((X.level r).XIsoOfEq (by omega : s + r = s' + r)).toLinearEquiv)
    (stemCongr_intertwine_system X h)

/-- Action of `stemChainModuleCongr X h` on a stage-$r$ generator `stemChainOf X s r x`. -/
@[simp, grind =] theorem stemChainModuleCongr_of (X : ChainSpectrum.{u} R) {s s' : ℤ} (h : s = s')
    (r : ℕ) (x : ↥((X.level r).X (s + r))) :
    stemChainModuleCongr X h (stemChainOf X s r x) =
      stemChainOf X s' r ((((X.level r).XIsoOfEq (by omega : s + r = s' + r)).hom).hom x) :=
  Module.DirectLimit.congr_apply_of (R := R) (ι := ℕ)
    (G := fun m ↦ ↥((X.level m).X (s + m))) (f := stepLinearSystem (stemChainStep X s))
    (G' := fun m ↦ ↥((X.level m).X (s' + m))) (f' := stepLinearSystem (stemChainStep X s'))
    (fun m ↦ ((X.level m).XIsoOfEq (by omega : s + m = s' + m)).toLinearEquiv)
    (stemCongr_intertwine_system X h) x

private theorem fibrantXIsoOfEq_eq_stemChainModuleCongr (X : ChainSpectrum.{u} R) (n : ℕ)
    {a b : ℤ} (hab : a = b) :
    ((fibrantLevelComplex X n).XIsoOfEq hab).hom =
      (stemChainModuleCongr X (by omega : a - ↑n = b - ↑n)).toModuleIso.hom := by
  subst hab; apply ModuleCat.hom_ext; apply Module.DirectLimit.hom_ext; intro q; ext y
  change stemChainOf X (a - n) q y = stemChainModuleCongr X rfl (stemChainOf X (a - n) q y)
  rw [stemChainModuleCongr_of]; simp

private theorem xIsoOfEq_apply_xIsoOfEq_apply (C : ChainComplex (ModuleCat.{u} R) ℤ) {a b c : ℤ}
    (h₁ : a = b) (h₂ : b = c) (y : ↥(C.X a)) :
    ((C.XIsoOfEq h₂).hom).hom (((C.XIsoOfEq h₁).hom).hom y) =
      ((C.XIsoOfEq (h₁.trans h₂)).hom).hom y := by subst h₁ h₂; simp

private theorem xIsoOfEq_d_apply (C : ChainComplex (ModuleCat.{u} R) ℤ) {i j i' j' : ℤ}
    (hi : i = i') (hj : j = j') (x : ↥(C.X i)) :
    ((C.XIsoOfEq hj).hom).hom ((C.d i j).hom x) =
      (C.d i' j').hom (((C.XIsoOfEq hi).hom).hom x) := by subst hi hj; rfl

/-- Stemwise $\Omega$-fibrant replacement `X^{\mathrm{fib}}` of a sequential chain spectrum `X`. -/
noncomputable def fibrantReplacement (X : ChainSpectrum.{u} R) : ChainSpectrum.{u} R where
  level := fibrantLevelComplex X
  bondingMap n k :=
    (stemChainModuleCongr X (by omega : k - ↑n = (k + 1) - ↑(n + 1))).toModuleIso.hom
  comm_d n k := by
    rw [fibrantXIsoOfEq_eq_stemChainModuleCongr X (n + 1) (sub_add_cancel k 1)]
    apply ModuleCat.hom_ext; apply Module.DirectLimit.hom_ext; intro r; ext x
    change stemChainModuleCongr X (by omega) (stemChainModuleCongr X (by omega)
        ((stemChainDiff X (k - n) (k - 1 - n)).hom (stemChainOf X (k - n) r x))) =
      (stemChainDiff X (k + 1 - ↑(n + 1)) (k - ↑(n + 1))).hom
        (stemChainModuleCongr X (by omega) (stemChainOf X (k - n) r x))
    rw [stemChainDiff_of_eq X (by omega : k - ↑n = (k - 1 - ↑n) + 1), stemChainModuleCongr_of,
      stemChainModuleCongr_of, stemChainModuleCongr_of,
      stemChainDiff_of_eq X (by omega : k + 1 - ↑(n + 1) = (k - ↑(n + 1)) + 1)]
    congr 1; rw [xIsoOfEq_apply_xIsoOfEq_apply]
    exact xIsoOfEq_d_apply (X.level r) (by omega) (by omega) x

/-- The level-$n$ chain complex of `fibrantReplacement X` is `fibrantLevelComplex X n`. -/
@[simp, grind =] theorem fibrantReplacement_level (X : ChainSpectrum.{u} R) (n : ℕ) :
    (fibrantReplacement X).level n = fibrantLevelComplex X n := rfl

/-- The bonding morphism of `fibrantReplacement X` at `(n, k)` is the stem congruence
isomorphism. -/
@[simp, grind =] theorem fibrantReplacement_bondingMap (X : ChainSpectrum.{u} R) (n : ℕ) (k : ℤ) :
    (fibrantReplacement X).bondingMap n k =
      (stemChainModuleCongr X (by omega : k - ↑n = (k + 1) - ↑(n + 1))).toModuleIso.hom := rfl

/-- Bonding morphisms of `fibrantReplacement X` are categorical isomorphisms in `ModuleCat R`. -/
instance instIsIsoFibrantReplacementBondingMap (X : ChainSpectrum.{u} R) (n : ℕ) (k : ℤ) :
    IsIso ((fibrantReplacement X).bondingMap n k) :=
  Iso.isIso_hom (stemChainModuleCongr X (by omega : k - ↑n = (k + 1) - ↑(n + 1))).toModuleIso

/-- Every stemwise fibrant replacement `fibrantReplacement X` is $\Omega$-fibrant. -/
instance instIsOmegaFibrantFibrantReplacement (X : ChainSpectrum.{u} R) :
    (fibrantReplacement X).IsOmegaFibrant :=
  isOmegaFibrant_of_isIso_bondingMap (fibrantReplacement X)

/-- Directed-system compatibility of a chain-spectrum morphism `f : X ⟶ Y` with `stemChainStep`. -/
theorem fibrantMap_intertwine_system {X Y : ChainSpectrum.{u} R} (f : X ⟶ Y) (n : ℕ) (k : ℤ) :
    ∀ i j (hij : i ≤ j),
      (((f.app j).f ((k - n) + j)).hom).comp
          (stepLinearSystem (stemChainStep X (k - n)) i j hij) =
        (stepLinearSystem (stemChainStep Y (k - n)) i j hij).comp
          (((f.app i).f ((k - n) + i)).hom) :=
  intertwine_stepLinearSystem (fun r ↦ ((f.app r).f ((k - n) + r)).hom) fun r ↦ by
    have heq_r : (k - (n : ℤ)) + ↑r + 1 = (k - n) + ↑(r + 1) := by omega
    have hmor : (X.bondingMap r ((k - ↑n) + ↑r) ≫ ((X.level (r + 1)).XIsoOfEq heq_r).hom) ≫
        (f.app (r + 1)).f ((k - ↑n) + ↑(r + 1)) =
      (f.app r).f ((k - ↑n) + ↑r) ≫
        (Y.bondingMap r ((k - ↑n) + ↑r) ≫ ((Y.level (r + 1)).XIsoOfEq heq_r).hom) := by
      rw [assoc, ← XIsoOfEq_hom_naturality (f.app (r + 1)) heq_r, ← assoc, f.comm_bonding, assoc]
    ext x; exact congr($(hmor).hom x)

/-- Action of the direct-limit map induced by `f : X ⟶ Y` on a stage-$r$ generator. -/
@[simp] theorem fibrantMap_of {X Y : ChainSpectrum.{u} R} (f : X ⟶ Y) (n : ℕ) (k : ℤ) (r : ℕ)
    (x : ↥((X.level r).X ((k - n) + r))) :
    Module.DirectLimit.map (fun m : ℕ ↦ ((f.app m).f ((k - n) + m)).hom)
        (fibrantMap_intertwine_system f n k) (stemChainOf X (k - n) r x) =
      stemChainOf Y (k - n) r (((f.app r).f ((k - n) + r)).hom x) :=
  Module.DirectLimit.map_apply_of (R := R) (ι := ℕ) (G := fun m ↦ ↥((X.level m).X ((k - n) + m)))
    (f := stepLinearSystem (stemChainStep X (k - n)))
    (G' := fun m ↦ ↥((Y.level m).X ((k - n) + m)))
    (f' := stepLinearSystem (stemChainStep Y (k - n)))
    (fun m ↦ ((f.app m).f ((k - n) + m)).hom) (fibrantMap_intertwine_system f n k) x

/-- Induced morphism `fibrantReplacement X ⟶ fibrantReplacement Y` from `f : X ⟶ Y`. -/
noncomputable def fibrantReplacementMap {X Y : ChainSpectrum.{u} R} (f : X ⟶ Y) :
    fibrantReplacement X ⟶ fibrantReplacement Y where
  app n :=
    { f := fun k ↦ ModuleCat.ofHom <| Module.DirectLimit.map
        (fun r : ℕ ↦ ((f.app r).f ((k - n) + r)).hom) (fibrantMap_intertwine_system f n k)
      comm' := fun i j hij ↦ by
        have hij' : i - (n : ℤ) = (j - n) + 1 := by change j + 1 = i at hij; omega
        apply ModuleCat.hom_ext; apply Module.DirectLimit.hom_ext; intro r; ext x
        change (stemChainDiff Y (i - n) (j - n)).hom (Module.DirectLimit.map _
            (fibrantMap_intertwine_system f n i) (stemChainOf X (i - n) r x)) =
          Module.DirectLimit.map _ (fibrantMap_intertwine_system f n j)
            ((stemChainDiff X (i - n) (j - n)).hom (stemChainOf X (i - n) r x))
        rw [fibrantMap_of f n i r x, stemChainDiff_of_eq Y hij', stemChainDiff_of_eq X hij',
          fibrantMap_of f n j r]
        congr 1; exact congr($((f.app r).comm ((i - ↑n) + ↑r) ((j - ↑n) + ↑r)).hom x) }
  comm_bonding n k := by
    apply ModuleCat.hom_ext; apply Module.DirectLimit.hom_ext; intro r; ext x
    change Module.DirectLimit.map _ (fibrantMap_intertwine_system f (n + 1) (k + 1))
        (stemChainModuleCongr X (by omega : k - ↑n = (k + 1) - ↑(n + 1))
          (stemChainOf X (k - n) r x)) =
      stemChainModuleCongr Y (by omega : k - ↑n = (k + 1) - ↑(n + 1))
        (Module.DirectLimit.map _ (fibrantMap_intertwine_system f n k)
          (stemChainOf X (k - n) r x))
    rw [stemChainModuleCongr_of, fibrantMap_of f (n + 1) (k + 1) r, fibrantMap_of f n k r,
      stemChainModuleCongr_of]
    congr 1; exact congr($((XIsoOfEq_hom_naturality (f.app r)
      (by omega : (k - (n : ℤ)) + ↑r = (k + 1 - ↑(n + 1)) + ↑r)).symm).hom x)

/-- The level-$n$, degree-$k$ component of `fibrantReplacementMap f` is the direct-limit map. -/
@[simp, grind =] theorem fibrantReplacementMap_app_f {X Y : ChainSpectrum.{u} R} (f : X ⟶ Y)
    (n : ℕ) (k : ℤ) :
    ((fibrantReplacementMap f).app n).f k = ModuleCat.ofHom (Module.DirectLimit.map
      (fun r : ℕ ↦ ((f.app r).f ((k - n) + r)).hom) (fibrantMap_intertwine_system f n k)) := rfl

variable (R) in
/-- Functorial stemwise $\Omega$-fibrant replacement `ChainSpectrum R ⥤ ChainSpectrum R`. -/
noncomputable def fibrantReplacementFunctor : ChainSpectrum.{u} R ⥤ ChainSpectrum.{u} R where
  obj := fibrantReplacement
  map := fibrantReplacementMap
  map_id X := by
    apply ChainSpectrum.hom_ext; intro n; apply HomologicalComplex.hom_ext _ _; intro k
    apply ModuleCat.hom_ext; apply Module.DirectLimit.hom_ext; intro r; ext x
    exact fibrantMap_of (𝟙 X) n k r x
  map_comp {X Y Z} f g := by
    apply ChainSpectrum.hom_ext; intro n; apply HomologicalComplex.hom_ext _ _; intro k
    apply ModuleCat.hom_ext; apply Module.DirectLimit.hom_ext; intro r; ext x
    change Module.DirectLimit.map _ (fibrantMap_intertwine_system (f ≫ g) n k)
        (stemChainOf X (k - n) r x) =
      Module.DirectLimit.map _ (fibrantMap_intertwine_system g n k)
        (Module.DirectLimit.map _ (fibrantMap_intertwine_system f n k) (stemChainOf X (k - n) r x))
    rw [fibrantMap_of (f ≫ g) n k r x, fibrantMap_of f n k r x, fibrantMap_of g n k r]; rfl

variable (R) in
/-- On objects, `fibrantReplacementFunctor R` sends `X` to `fibrantReplacement X`. -/
@[simp, grind =] theorem fibrantReplacementFunctor_obj (X : ChainSpectrum.{u} R) :
    (fibrantReplacementFunctor R).obj X = fibrantReplacement X := rfl

variable (R) in
/-- On morphisms, `fibrantReplacementFunctor R` sends `f` to `fibrantReplacementMap f`. -/
@[simp, grind =] theorem fibrantReplacementFunctor_map {X Y : ChainSpectrum.{u} R} (f : X ⟶ Y) :
    (fibrantReplacementFunctor R).map f = fibrantReplacementMap f := rfl

/-- Levelwise chain-complex insertion `X.level n ⟶ (fibrantReplacement X).level n`. -/
noncomputable def toFibrantReplacementApp (X : ChainSpectrum.{u} R) (n : ℕ) :
    X.level n ⟶ fibrantLevelComplex X n where
  f k := ((X.level n).XIsoOfEq (by omega : k = (k - ↑n) + ↑n)).hom ≫
    ModuleCat.ofHom (stemChainOf X (k - n) n)
  comm' i j hij := by
    have hij' : i - (n : ℤ) = (j - n) + 1 := by change j + 1 = i at hij; omega
    apply ModuleCat.hom_ext; ext x
    have hd := stemChainDiff_of_eq X hij' n
      ((((X.level n).XIsoOfEq (by omega : i = (i - ↑n) + ↑n)).hom).hom x)
    exact hd.trans (congrArg (stemChainOf X (j - n) n)
      (xIsoOfEq_d_apply (X.level n) (by omega) (by omega) x).symm)

/-- The degree-$k$ component of `toFibrantReplacementApp X n` is `XIsoOfEq ≫ stemChainOf`. -/
@[simp, grind =] theorem toFibrantReplacementApp_f (X : ChainSpectrum.{u} R) (n : ℕ) (k : ℤ) :
    (toFibrantReplacementApp X n).f k =
      ((X.level n).XIsoOfEq (by omega : k = (k - ↑n) + ↑n)).hom ≫
        ModuleCat.ofHom (stemChainOf X (k - n) n) := rfl

private theorem stemChainOf_succ_step (X : ChainSpectrum.{u} R) (s : ℤ) (r : ℕ)
    (x : ↥((X.level r).X (s + r))) : stemChainOf X s (r + 1) (stemChainStep X s r x) =
      stemChainOf X s r x := directLimit_of_step_succ (stemChainStep X s) r x

/-- Bonding compatibility for `toFibrantReplacementApp`. -/
theorem toFibrantReplacementApp_comm_bonding (X : ChainSpectrum.{u} R) (n : ℕ) (k : ℤ) :
    X.bondingMap n k ≫ (toFibrantReplacementApp X (n + 1)).f (k + 1) =
      (toFibrantReplacementApp X n).f k ≫ (fibrantReplacement X).bondingMap n k := by
  have hlin_congr : (stemChainModuleCongr X
        (by omega : k - ↑n = (k + 1) - ↑(n + 1))).toLinearMap.comp (stemChainOf X (k - ↑n) n :
          ↥((X.level n).X ((k - ↑n) + ↑n)) →ₗ[R] stemChainModule X (k - ↑n)) =
      (stemChainOf X (k + 1 - ↑(n + 1)) n).comp
        (((X.level n).XIsoOfEq (by omega : (k - ↑n) + ↑n = (k + 1 - ↑(n + 1)) + ↑n)).hom).hom :=
    LinearMap.ext (stemChainModuleCongr_of X (by omega : k - ↑n = (k + 1) - ↑(n + 1)) n)
  have hlin_step : (stemChainOf X (k + 1 - ↑(n + 1)) (n + 1)).comp
        (stemChainStep X (k + 1 - ↑(n + 1)) n) = stemChainOf X (k + 1 - ↑(n + 1)) n :=
    LinearMap.ext (stemChainOf_succ_step X (k + 1 - ↑(n + 1)) n)
  have hmor : X.bondingMap n k ≫ (((X.level (n + 1)).XIsoOfEq
        (by omega : k + 1 = (k + 1 - ↑(n + 1)) + ↑(n + 1))).hom ≫
        ModuleCat.ofHom (stemChainOf X (k + 1 - ↑(n + 1)) (n + 1))) =
      (((X.level n).XIsoOfEq (by omega : k = (k - ↑n) + ↑n)).hom ≫
        ModuleCat.ofHom (stemChainOf X (k - ↑n) n)) ≫ ModuleCat.ofHom
        (stemChainModuleCongr X (by omega : k - ↑n = (k + 1) - ↑(n + 1))).toLinearMap := by
    rw [assoc ((X.level n).XIsoOfEq (by omega : k = (k - ↑n) + ↑n)).hom, ← ModuleCat.ofHom_comp,
      hlin_congr, ModuleCat.ofHom_comp, ModuleCat.ofHom_hom,
      ← assoc ((X.level n).XIsoOfEq (by omega : k = (k - ↑n) + ↑n)).hom,
      XIsoOfEq_hom_comp_XIsoOfEq_hom, ← hlin_step, ModuleCat.ofHom_comp]
    dsimp only [stemChainStep]
    rw [ModuleCat.ofHom_comp, ModuleCat.ofHom_hom, ModuleCat.ofHom_hom,
      ← assoc ((X.level n).XIsoOfEq (by omega : k = (k + 1 - ↑(n + 1)) + ↑n)).hom,
      ← assoc ((X.level n).XIsoOfEq (by omega : k = (k + 1 - ↑(n + 1)) + ↑n)).hom,
      ← assoc (X.bondingMap n k)]
    congr 1; rw [assoc]
    exact (xIsoOfEq_comp_bondingMap_comp_xIsoOfEq X n (by omega : k = (k + 1 - ↑(n + 1)) + ↑n)
      (by omega : (k + 1 - ↑(n + 1)) + ↑n + 1 = (k + 1 - ↑(n + 1)) + ↑(n + 1))).symm
  exact hmor

/-- Natural colimit-insertion morphism `η_X : X ⟶ fibrantReplacement X`. -/
noncomputable def toFibrantReplacement (X : ChainSpectrum.{u} R) : X ⟶ fibrantReplacement X where
  app := toFibrantReplacementApp X
  comm_bonding := toFibrantReplacementApp_comm_bonding X

/-- The level-$n$ component of `toFibrantReplacement X` is `toFibrantReplacementApp X n`. -/
@[simp, grind =] theorem toFibrantReplacement_app (X : ChainSpectrum.{u} R) (n : ℕ) :
    (toFibrantReplacement X).app n = toFibrantReplacementApp X n := rfl

variable (R) in
/-- Natural transformation `𝟭 (ChainSpectrum R) ⟶ fibrantReplacementFunctor R`. -/
noncomputable def toFibrantReplacementNatTrans :
    𝟭 (ChainSpectrum.{u} R) ⟶ fibrantReplacementFunctor R where
  app := toFibrantReplacement
  naturality X Y f := by
    apply ChainSpectrum.hom_ext; intro n; apply HomologicalComplex.hom_ext _ _; intro k
    have hnat_eq : (f.app n).f k ≫ (((Y.level n).XIsoOfEq (by omega : k = (k - ↑n) + ↑n)).hom ≫
          ModuleCat.ofHom (stemChainOf Y (k - ↑n) n)) =
        (((X.level n).XIsoOfEq (by omega : k = (k - ↑n) + ↑n)).hom ≫
          ModuleCat.ofHom (stemChainOf X (k - ↑n) n)) ≫
        ModuleCat.ofHom (Module.DirectLimit.map (fun r : ℕ ↦ ((f.app r).f ((k - n) + r)).hom)
          (fibrantMap_intertwine_system f n k)) := by
      apply ModuleCat.hom_ext; refine LinearMap.ext fun x ↦ ?_
      have hnat := XIsoOfEq_hom_naturality (f.app n) (by omega : k = (k - ↑n) + ↑n)
      have hf := fibrantMap_of f n k n
        ((((X.level n).XIsoOfEq (by omega : k = (k - ↑n) + ↑n)).hom).hom x)
      exact (congrArg (stemChainOf Y (k - ↑n) n) congr($(hnat).hom x)).trans hf.symm
    exact hnat_eq

variable (R) in
/-- The component of `toFibrantReplacementNatTrans R` at `X` is `toFibrantReplacement X`. -/
@[simp, grind =] theorem toFibrantReplacementNatTrans_app (X : ChainSpectrum.{u} R) :
    (toFibrantReplacementNatTrans R).app X = toFibrantReplacement X := rfl

private noncomputable def sc'Congr {C : ChainComplex (ModuleCat.{u} R) ℤ} {i₁ j₁ k₁ i₂ j₂ k₂ : ℤ}
    (hi : i₁ = i₂) (hj : j₁ = j₂) (hk : k₁ = k₂) : C.sc' i₁ j₁ k₁ ≅ C.sc' i₂ j₂ k₂ :=
  ShortComplex.isoMk (C.XIsoOfEq hi) (C.XIsoOfEq hj) (C.XIsoOfEq hk)
    (by subst hi hj; simp) (by subst hj hk; simp)

private noncomputable def stemShortComplexStep (X : ChainSpectrum.{u} R) (t : ℤ) (r : ℕ) :
    (X.level r).sc' ((t + 1) + r) (t + r) ((t - 1) + r) ⟶
      (X.level (r + 1)).sc' ((t + 1) + ↑(r + 1)) (t + ↑(r + 1)) ((t - 1) + ↑(r + 1)) :=
  (sc'Congr (by omega) rfl (by omega)).hom ≫ X.bondingSc'Hom r (t + r) ≫
    (sc'Congr (by omega) (by omega) (by omega)).hom

private theorem stemShortComplexStep_τ₁ (X : ChainSpectrum.{u} R) (t : ℤ) (r : ℕ) :
    (stemShortComplexStep X t r).τ₁.hom = stemChainStep X (t + 1) r := by
  have hτ : (stemShortComplexStep X t r).τ₁ =
      ((X.level r).XIsoOfEq (by omega : (t + 1) + (r : ℤ) = t + r + 1)).hom ≫
        X.bondingMap r (t + r + 1) ≫
        ((X.level (r + 1)).XIsoOfEq (by omega : t + ↑r + 1 + 1 = (t + 1) + ↑(r + 1))).hom := by
    simp [stemShortComplexStep, sc'Congr]
  rw [hτ, xIsoOfEq_comp_bondingMap_comp_xIsoOfEq X r (by omega : (t + 1) + (r : ℤ) = t + r + 1)
    (by omega : t + ↑r + 1 + 1 = (t + 1) + ↑(r + 1))]; rfl

private theorem stemShortComplexStep_τ₂ (X : ChainSpectrum.{u} R) (t : ℤ) (r : ℕ) :
    (stemShortComplexStep X t r).τ₂.hom = stemChainStep X t r := by
  have hτ : (stemShortComplexStep X t r).τ₂ = X.bondingMap r (t + r) ≫
      ((X.level (r + 1)).XIsoOfEq (by omega : t + ↑r + 1 = t + ↑(r + 1))).hom := by
    simp [stemShortComplexStep, sc'Congr]
  rw [hτ]; rfl

private theorem stemShortComplexStep_τ₃ (X : ChainSpectrum.{u} R) (t : ℤ) (r : ℕ) :
    (stemShortComplexStep X t r).τ₃.hom = stemChainStep X (t - 1) r := by
  have hτ : (stemShortComplexStep X t r).τ₃ =
      ((X.level r).XIsoOfEq (by omega : (t - 1) + (r : ℤ) = t + r - 1)).hom ≫
        (X.bondingMap r (t + ↑r - 1) ≫ ((X.level (r + 1)).XIsoOfEq
          (by omega : t + ↑r - 1 + 1 = t + ↑r + 1 - 1)).hom) ≫
        ((X.level (r + 1)).XIsoOfEq (by omega : t + ↑r + 1 - 1 = (t - 1) + ↑(r + 1))).hom := by
    simp [stemShortComplexStep, sc'Congr]
  have hcomp : ((X.level r).XIsoOfEq (by omega : (t - 1) + (r : ℤ) = t + r - 1)).hom ≫
        (X.bondingMap r (t + ↑r - 1) ≫ ((X.level (r + 1)).XIsoOfEq
          (by omega : t + ↑r - 1 + 1 = t + ↑r + 1 - 1)).hom) ≫
        ((X.level (r + 1)).XIsoOfEq (by omega : t + ↑r + 1 - 1 = (t - 1) + ↑(r + 1))).hom =
      X.bondingMap r ((t - 1) + ↑r) ≫
        ((X.level (r + 1)).XIsoOfEq (by omega : (t - 1) + ↑r + 1 = (t - 1) + ↑(r + 1))).hom := by
    rw [assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom]
    exact xIsoOfEq_comp_bondingMap_comp_xIsoOfEq X r
      (by omega : (t - 1) + (r : ℤ) = t + r - 1) (by omega : t + ↑r - 1 + 1 = (t - 1) + ↑(r + 1))
  rw [hτ, hcomp]; rfl

private noncomputable def stemZeroEquiv (X : ChainSpectrum.{u} R) (s : ℤ)
    (τ : ∀ r : ℕ, ↥((X.level r).X (s + r)) →ₗ[R] ↥((X.level (r + 1)).X (s + ↑(r + 1))))
    (hτ : ∀ r : ℕ, τ r = stemChainStep X s r) :
    Module.DirectLimit (fun r : ℕ ↦ ↥((X.level r).X (s + r))) (stepLinearSystem τ) ≃ₗ[R]
      stemChainModule X (s - (0 : ℕ)) :=
  Module.DirectLimit.congr
    (fun r ↦ ((X.level r).XIsoOfEq (by omega : s + ↑r = (s - (0 : ℕ)) + ↑r)).toLinearEquiv)
    (intertwine_stepLinearSystem (fun r ↦ ((X.level r).XIsoOfEq
        (by omega : s + ↑r = (s - (0 : ℕ)) + ↑r)).toLinearEquiv.toLinearMap) fun r ↦ by
      rw [hτ r]; simpa only [stepLinearSystem_succ] using
        stemCongr_intertwine_system X (by omega : s = s - (0 : ℕ)) r (r + 1) (Nat.le_succ r))

private theorem stemZeroEquiv_of (X : ChainSpectrum.{u} R) (s : ℤ)
    (τ : ∀ r : ℕ, ↥((X.level r).X (s + r)) →ₗ[R] ↥((X.level (r + 1)).X (s + ↑(r + 1))))
    (hτ : ∀ r : ℕ, τ r = stemChainStep X s r) (r : ℕ) (x : ↥((X.level r).X (s + r))) :
    stemZeroEquiv X s τ hτ (Module.DirectLimit.of R ℕ (fun m ↦ ↥((X.level m).X (s + m)))
        (stepLinearSystem τ) r x) =
      stemChainOf X (s - (0 : ℕ)) r
        ((((X.level r).XIsoOfEq (by omega : s + ↑r = (s - (0 : ℕ)) + ↑r)).hom).hom x) :=
  Module.DirectLimit.congr_apply_of (R := R) (ι := ℕ)
    (G := fun m ↦ ↥((X.level m).X (s + m))) (f := stepLinearSystem τ)
    (G' := fun m ↦ ↥((X.level m).X ((s - (0 : ℕ)) + m)))
    (f' := stepLinearSystem (stemChainStep X (s - (0 : ℕ))))
    (fun m ↦ ((X.level m).XIsoOfEq (by omega : s + ↑m = (s - (0 : ℕ)) + ↑m)).toLinearEquiv) _ x

private theorem stemZeroEquiv_diff_comm (X : ChainSpectrum.{u} R) (s₁ s₂ : ℤ) (hs : s₁ = s₂ + 1)
    (τ₁ : ∀ r : ℕ, ↥((X.level r).X (s₁ + r)) →ₗ[R] ↥((X.level (r + 1)).X (s₁ + ↑(r + 1))))
    (hτ₁ : ∀ r : ℕ, τ₁ r = stemChainStep X s₁ r)
    (τ₂ : ∀ r : ℕ, ↥((X.level r).X (s₂ + r)) →ₗ[R] ↥((X.level (r + 1)).X (s₂ + ↑(r + 1))))
    (hτ₂ : ∀ r : ℕ, τ₂ r = stemChainStep X s₂ r)
    (hint : ∀ i j (hij : i ≤ j),
      (((X.level j).d (s₁ + j) (s₂ + j)).hom).comp (stepLinearSystem τ₁ i j hij) =
        (stepLinearSystem τ₂ i j hij).comp (((X.level i).d (s₁ + i) (s₂ + i)).hom)) :
    (stemZeroEquiv X s₁ τ₁ hτ₁).toModuleIso.hom ≫ stemChainDiff X (s₁ - (0 : ℕ)) (s₂ - (0 : ℕ)) =
      ModuleCat.ofHom (Module.DirectLimit.map (fun r ↦ ((X.level r).d (s₁ + r) (s₂ + r)).hom) hint)
        ≫ (stemZeroEquiv X s₂ τ₂ hτ₂).toModuleIso.hom := by
  apply ModuleCat.hom_ext; apply Module.DirectLimit.hom_ext; intro r; ext x
  have hc₁ := stemZeroEquiv_of X s₁ τ₁ hτ₁ r x
  have hc₂ := stemZeroEquiv_of X s₂ τ₂ hτ₂ r (((X.level r).d (s₁ + r) (s₂ + r)).hom x)
  have hm := Module.DirectLimit.map_apply_of (fun n ↦ ((X.level n).d (s₁ + n) (s₂ + n)).hom) hint x
  have hd := stemChainDiff_of_eq X (by omega : s₁ - (0 : ℕ) = (s₂ - (0 : ℕ)) + 1) r
    ((((X.level r).XIsoOfEq (by omega : s₁ + ↑r = (s₁ - (0 : ℕ)) + ↑r)).hom).hom x)
  exact (congrArg (stemChainDiff X (s₁ - (0 : ℕ)) (s₂ - (0 : ℕ))).hom hc₁).trans <| hd.trans <|
    (congrArg (stemChainOf X (s₂ - (0 : ℕ)) r)
      (xIsoOfEq_d_apply (X.level r) (by omega) (by omega) x).symm).trans <|
      hc₂.symm.trans (congrArg (stemZeroEquiv X s₂ τ₂ hτ₂) hm.symm)

private noncomputable def fibrantLevelZeroScIso (X : ChainSpectrum.{u} R) (t : ℤ) :
    shortComplexOfStepDirectLimit
        (fun r : ℕ ↦ (X.level r).sc' ((t + 1) + r) (t + r) ((t - 1) + r))
        (stemShortComplexStep X t) ≅
      ((fibrantReplacement X).level 0).sc' (t + 1) t (t - 1) :=
  ShortComplex.isoMk
    (stemZeroEquiv X (t + 1) _ (stemShortComplexStep_τ₁ X t)).toModuleIso
    (stemZeroEquiv X t _ (stemShortComplexStep_τ₂ X t)).toModuleIso
    (stemZeroEquiv X (t - 1) _ (stemShortComplexStep_τ₃ X t)).toModuleIso
    (stemZeroEquiv_diff_comm X (t + 1) t rfl _ (stemShortComplexStep_τ₁ X t) _
      (stemShortComplexStep_τ₂ X t) (stepShortComplex_intertwine_f _ (stemShortComplexStep X t)))
    (stemZeroEquiv_diff_comm X t (t - 1) (by omega) _ (stemShortComplexStep_τ₂ X t) _
      (stemShortComplexStep_τ₃ X t) (stepShortComplex_intertwine_g _ (stemShortComplexStep X t)))

private theorem sc'Congr_comp {C : ChainComplex (ModuleCat.{u} R) ℤ}
    {i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ : ℤ} (hi₁ : i₁ = i₂) (hj₁ : j₁ = j₂) (hk₁ : k₁ = k₂)
    (hi₂ : i₂ = i₃) (hj₂ : j₂ = j₃) (hk₂ : k₂ = k₃) :
    (sc'Congr (C := C) hi₁ hj₁ hk₁).hom ≫ (sc'Congr (C := C) hi₂ hj₂ hk₂).hom =
      (sc'Congr (C := C) (hi₁.trans hi₂) (hj₁.trans hj₂) (hk₁.trans hk₂)).hom := by
  ext <;> simp [sc'Congr]

private theorem sc'Congr_refl {C : ChainComplex (ModuleCat.{u} R) ℤ} (i j k : ℤ) :
    (sc'Congr (C := C) (rfl : i = i) (rfl : j = j) (rfl : k = k)).hom = 𝟙 _ := by
  ext <;> simp [sc'Congr]

private theorem homologyIsoSc'_inv_comp_homologyEqIso_comp_hom
    (C : ChainComplex (ModuleCat.{u} R) ℤ) {a b : ℤ} (hab : a = b) :
    (ChainSpectrum.homologyIsoSc' C a).inv ≫ (homologyEqIso C hab).hom ≫
        (ChainSpectrum.homologyIsoSc' C b).hom =
      ShortComplex.homologyMap
        (sc'Congr (C := C) (by omega : a + 1 = b + 1) hab (by omega : a - 1 = b - 1)).hom := by
  subst hab; rw [homologyEqIso_refl, Iso.refl_hom, id_comp, Iso.inv_hom_id, sc'Congr_refl,
    ShortComplex.homologyMap_id]

private noncomputable def levelToFibrantZeroScHom (X : ChainSpectrum.{u} R) (t : ℤ) (r : ℕ) :
    (X.level r).sc' (t + r + 1) (t + r) (t + r - 1) ⟶
      ((fibrantReplacement X).level 0).sc' (t + 1) t (t - 1) :=
  (sc'Congr (by omega) rfl (by omega)).hom ≫ shortComplexOfStepDirectLimitOf
    (fun m : ℕ ↦ (X.level m).sc' ((t + 1) + m) (t + m) ((t - 1) + m))
    (stemShortComplexStep X t) r ≫ (fibrantLevelZeroScIso X t).hom

private noncomputable def levelToFibrantZeroHomology (X : ChainSpectrum.{u} R) (t : ℤ) (r : ℕ) :
    (X.level r).homology (t + r) ⟶ ((fibrantReplacement X).level 0).homology (t + (0 : ℕ)) :=
  (ChainSpectrum.homologyIsoSc' (X.level r) (t + r)).hom ≫
    ShortComplex.homologyMap (levelToFibrantZeroScHom X t r) ≫
    (ChainSpectrum.homologyIsoSc' ((fibrantReplacement X).level 0) t).inv ≫
    (homologyEqIso ((fibrantReplacement X).level 0) (by omega : t = t + (0 : ℕ))).hom

private theorem levelToFibrantZeroHomology_step (X : ChainSpectrum.{u} R) (t : ℤ) (r : ℕ) :
    ((levelToFibrantZeroHomology X t (r + 1)).hom).comp (X.stemHomologyStep t r) =
      (levelToFibrantZeroHomology X t r).hom := by
  have heq_idx : t + (r : ℤ) + 1 = t + ↑(r + 1) := by omega
  let S : ℕ → ShortComplex (ModuleCat.{u} R) :=
    fun m ↦ (X.level m).sc' ((t + 1) + m) (t + m) ((t - 1) + m)
  have hsc : X.bondingSc'Hom r (t + r) ≫ (sc'Congr (by omega : t + ↑r + 1 + 1 = t + ↑(r + 1) + 1)
        heq_idx (by omega : t + ↑r + 1 - 1 = t + ↑(r + 1) - 1)).hom ≫
      levelToFibrantZeroScHom X t (r + 1) = levelToFibrantZeroScHom X t r := by
    dsimp only [levelToFibrantZeroScHom]; rw [← assoc (sc'Congr _ _ _).hom, sc'Congr_comp]
    have hstep_cancel : (X.bondingSc'Hom r (t + r) ≫ (sc'Congr
            (by omega : t + ↑r + 1 + 1 = (t + 1) + ↑(r + 1)) heq_idx
            (by omega : t + ↑r + 1 - 1 = (t - 1) + ↑(r + 1))).hom) ≫
          shortComplexOfStepDirectLimitOf S (stemShortComplexStep X t) (r + 1) =
        (sc'Congr (by omega : t + ↑r + 1 = (t + 1) + ↑r) rfl
          (by omega : t + ↑r - 1 = (t - 1) + ↑r)).hom ≫
          shortComplexOfStepDirectLimitOf S (stemShortComplexStep X t) r := by
      have hleft := congrArg ((sc'Congr (C := X.level r)
          (by omega : t + ↑r + 1 = (t + 1) + ↑r) rfl
          (by omega : t + ↑r - 1 = (t - 1) + ↑r)).hom ≫ ·)
        (shortComplexOfStepDirectLimitOf_step S (stemShortComplexStep X t) r)
      dsimp only [stemShortComplexStep] at hleft
      rw [← assoc, ← assoc, sc'Congr_comp, sc'Congr_refl, id_comp] at hleft; exact hleft
    rw [← assoc (X.bondingSc'Hom r (t + r)), ← assoc (X.bondingSc'Hom r (t + r) ≫ _),
      hstep_cancel, assoc]
  have hmid := homologyIsoSc'_inv_comp_homologyEqIso_comp_hom (X.level (r + 1)) heq_idx
  have hcat : (X.homologyBondingCatMap r (t + r) ≫ (homologyEqIso (X.level (r + 1)) heq_idx).hom) ≫
      levelToFibrantZeroHomology X t (r + 1) = levelToFibrantZeroHomology X t r := by
    rw [homologyBondingCatMap_def]; dsimp only [levelToFibrantZeroHomology]; simp only [assoc]
    rw [← assoc (homologyEqIso (X.level (r + 1)) heq_idx).hom,
      ← assoc (homologyIsoSc' (X.level (r + 1)) (t + r + 1)).inv, hmid]
    simp only [← assoc (ShortComplex.homologyMap _), ← ShortComplex.homologyMap_comp]; rw [hsc]
  rw [stemHomologyStep_def]; ext x; exact congr($(hcat).hom x)

private theorem bijective_stableHomologyToFibrantLevelZero (X : ChainSpectrum.{u} R) (t : ℤ) :
    Function.Bijective (Module.DirectLimit.lift R ℕ (fun r : ℕ ↦ ↥((X.level r).homology (t + r)))
      (stepLinearSystem (X.stemHomologyStep t)) (fun r : ℕ ↦ (levelToFibrantZeroHomology X t r).hom)
      (compat_stepLinearSystem _ (levelToFibrantZeroHomology_step X t))) := by
  set S : ℕ → ShortComplex (ModuleCat.{u} R) :=
    fun r ↦ (X.level r).sc' ((t + 1) + r) (t + r) ((t - 1) + r)
  have hbij_core := bijective_homologyOfStepDirectLimitFromColimit S (stemShortComplexStep X t)
  let e_stage : ∀ r : ℕ, ↥((X.level r).homology (t + r)) ≃ₗ[R] ↥((S r).homology) := fun r ↦
    (homologyIsoSc' (X.level r) (t + r) ≪≫ ShortComplex.homologyMapIso (sc'Congr
      (by omega : t + ↑r + 1 = (t + 1) + ↑r) rfl
      (by omega : t + ↑r - 1 = (t - 1) + ↑r))).toLinearEquiv
  have he_intertwine : ∀ r : ℕ, (e_stage (r + 1)).toLinearMap.comp (X.stemHomologyStep t r) =
      ((ShortComplex.homologyMap (stemShortComplexStep X t r)).hom).comp
        (e_stage r).toLinearMap := fun r ↦ by
    have heq_idx : t + (r : ℤ) + 1 = t + ↑(r + 1) := by omega
    have hmid := homologyIsoSc'_inv_comp_homologyEqIso_comp_hom (X.level (r + 1)) heq_idx
    have hcat : (X.homologyBondingCatMap r (t + r) ≫ (homologyEqIso (X.level (r + 1)) heq_idx).hom)
          ≫ ((homologyIsoSc' (X.level (r + 1)) (t + ↑(r + 1))).hom ≫ ShortComplex.homologyMap
            (sc'Congr (by omega : t + ↑(r + 1) + 1 = (t + 1) + ↑(r + 1)) rfl
              (by omega : t + ↑(r + 1) - 1 = (t - 1) + ↑(r + 1))).hom) =
        ((homologyIsoSc' (X.level r) (t + r)).hom ≫ ShortComplex.homologyMap
            (sc'Congr (by omega : t + ↑r + 1 = (t + 1) + ↑r) rfl
              (by omega : t + ↑r - 1 = (t - 1) + ↑r)).hom) ≫
          ShortComplex.homologyMap (stemShortComplexStep X t r) := by
      rw [homologyBondingCatMap_def]; dsimp only [stemShortComplexStep]; simp only [assoc]
      rw [← assoc (homologyEqIso (X.level (r + 1)) heq_idx).hom,
        ← assoc (homologyIsoSc' (X.level (r + 1)) (t + r + 1)).inv, hmid,
        ← ShortComplex.homologyMap_comp, sc'Congr_comp, ← ShortComplex.homologyMap_comp,
        ← ShortComplex.homologyMap_comp, ← assoc (sc'Congr _ _ _).hom, sc'Congr_comp,
        sc'Congr_refl, id_comp]
    rw [stemHomologyStep_def]; ext x; exact congr($(hcat).hom x)
  let e_colim := Module.DirectLimit.congr e_stage
    (intertwine_stepLinearSystem (fun r ↦ (e_stage r).toLinearMap) he_intertwine)
  let e_cod : ↥((shortComplexOfStepDirectLimit S (stemShortComplexStep X t)).homology) ≃ₗ[R]
      ↥(((fibrantReplacement X).level 0).homology (t + (0 : ℕ))) :=
    (ShortComplex.homologyMapIso (fibrantLevelZeroScIso X t)).toLinearEquiv ≪≫ₗ
      (homologyIsoSc' ((fibrantReplacement X).level 0) t).symm.toLinearEquiv ≪≫ₗ
      (homologyEqIso ((fibrantReplacement X).level 0) (by omega : t = t + (0 : ℕ))).toLinearEquiv
  set Φ_core := Module.DirectLimit.lift R ℕ (fun r ↦ ↥(S r).homology)
    (stepLinearSystem fun r ↦ (ShortComplex.homologyMap (stemShortComplexStep X t r)).hom)
    (fun r ↦ (ShortComplex.homologyMap
      (shortComplexOfStepDirectLimitOf S (stemShortComplexStep X t) r)).hom)
    (compat_stepLinearSystem _ fun r ↦ by
      ext x; have hcomp := ShortComplex.homologyMap_comp (stemShortComplexStep X t r)
        (shortComplexOfStepDirectLimitOf S (stemShortComplexStep X t) (r + 1))
      rw [shortComplexOfStepDirectLimitOf_step] at hcomp; exact congr($(hcomp.symm).hom x))
  have hfactor : Module.DirectLimit.lift R ℕ (fun r : ℕ ↦ ↥((X.level r).homology (t + r)))
        (stepLinearSystem (X.stemHomologyStep t)) (fun r ↦ (levelToFibrantZeroHomology X t r).hom)
        (compat_stepLinearSystem _ (levelToFibrantZeroHomology_step X t)) =
      e_cod.toLinearMap.comp (Φ_core.comp e_colim.toLinearMap) := by
    apply Module.DirectLimit.hom_ext; intro r; ext x
    simp only [LinearMap.comp_apply, Module.DirectLimit.lift_of]
    have hcongr : e_colim (Module.DirectLimit.of R ℕ (fun r : ℕ ↦ ↥((X.level r).homology (t + r)))
          (stepLinearSystem (X.stemHomologyStep t)) r x) =
        Module.DirectLimit.of R ℕ (fun r : ℕ ↦ ↥((S r).homology))
          (stepLinearSystem fun r ↦ (ShortComplex.homologyMap (stemShortComplexStep X t r)).hom) r
          (e_stage r x) := Module.DirectLimit.congr_apply_of e_stage _ x
    change (levelToFibrantZeroHomology X t r).hom x = e_cod (Φ_core (e_colim _))
    rw [hcongr, Module.DirectLimit.lift_of]
    dsimp only [e_cod, e_stage, levelToFibrantZeroHomology, levelToFibrantZeroScHom]
    rw [ShortComplex.homologyMap_comp, ShortComplex.homologyMap_comp]; rfl
  rw [hfactor]; exact e_cod.bijective.comp (hbij_core.comp e_colim.bijective)

private noncomputable def fibrantIteratedBondingScHom (X : ChainSpectrum.{u} R) (t : ℤ) : ∀ r : ℕ,
    ((fibrantReplacement X).level 0).sc' (t + 1) t (t - 1) ⟶
      ((fibrantReplacement X).level r).sc' (t + r + 1) (t + r) (t + r - 1)
  | 0 => (sc'Congr (by omega) (by omega) (by omega)).hom
  | r + 1 => fibrantIteratedBondingScHom X t r ≫
      (fibrantReplacement X).bondingSc'Hom r (t + r) ≫
      (sc'Congr (by omega) (by omega) (by omega)).hom

private theorem stemChainModuleCongr_comp_eq (X : ChainSpectrum.{u} R) {a b c : ℤ}
    (h₁ : a = b) (h₂ : b = c) :
    (stemChainModuleCongr X h₁).toModuleIso.hom ≫
        (stemChainModuleCongr X h₂).toModuleIso.hom =
      (stemChainModuleCongr X (h₁.trans h₂)).toModuleIso.hom := by
  apply ModuleCat.hom_ext; apply Module.DirectLimit.hom_ext; intro q; ext y
  change stemChainModuleCongr X h₂ (stemChainModuleCongr X h₁ (stemChainOf X a q y)) =
    stemChainModuleCongr X (h₁.trans h₂) (stemChainOf X a q y)
  rw [stemChainModuleCongr_of, stemChainModuleCongr_of, stemChainModuleCongr_of,
    xIsoOfEq_apply_xIsoOfEq_apply]

private theorem fibrantIteratedBondingScHom_τ (X : ChainSpectrum.{u} R) (t : ℤ) (r : ℕ) :
    (fibrantIteratedBondingScHom X t r).τ₁ =
        (stemChainModuleCongr X (by omega : (t + 1) - (0 : ℕ) = (t + ↑r + 1) - ↑r)).toModuleIso.hom
      ∧ (fibrantIteratedBondingScHom X t r).τ₂ =
        (stemChainModuleCongr X (by omega : t - (0 : ℕ) = (t + ↑r) - ↑r)).toModuleIso.hom
      ∧ (fibrantIteratedBondingScHom X t r).τ₃ =
        (stemChainModuleCongr X
          (by omega : (t - 1) - (0 : ℕ) = (t + ↑r - 1) - ↑r)).toModuleIso.hom := by
  induction r with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> exact fibrantXIsoOfEq_eq_stemChainModuleCongr X 0 (by omega)
  | succ r ih =>
    rcases ih with ⟨ih₁, ih₂, ih₃⟩; refine ⟨?_, ?_, ?_⟩
    · change (fibrantIteratedBondingScHom X t r).τ₁ ≫
          (fibrantReplacement X).bondingMap r (t + r + 1) ≫
          ((fibrantLevelComplex X (r + 1)).XIsoOfEq
            (by omega : t + ↑r + 1 + 1 = t + ↑(r + 1) + 1)).hom = _
      rw [ih₁, fibrantXIsoOfEq_eq_stemChainModuleCongr X (r + 1)
        (by omega : t + ↑r + 1 + 1 = t + ↑(r + 1) + 1)]
      exact (assoc _ _ _).symm.trans ((congrArg (· ≫ _) (stemChainModuleCongr_comp_eq X _ _)).trans
        (stemChainModuleCongr_comp_eq X _ _))
    · change (fibrantIteratedBondingScHom X t r).τ₂ ≫
          (fibrantReplacement X).bondingMap r (t + r) ≫
          ((fibrantLevelComplex X (r + 1)).XIsoOfEq (by omega : t + ↑r + 1 = t + ↑(r + 1))).hom = _
      rw [ih₂, fibrantXIsoOfEq_eq_stemChainModuleCongr X (r + 1)
        (by omega : t + ↑r + 1 = t + ↑(r + 1))]
      exact (assoc _ _ _).symm.trans ((congrArg (· ≫ _) (stemChainModuleCongr_comp_eq X _ _)).trans
        (stemChainModuleCongr_comp_eq X _ _))
    · change (fibrantIteratedBondingScHom X t r).τ₃ ≫
          ((fibrantReplacement X).bondingMap r (t + r - 1) ≫
            ((fibrantLevelComplex X (r + 1)).XIsoOfEq
              (by omega : t + ↑r - 1 + 1 = t + ↑r + 1 - 1)).hom) ≫
          ((fibrantLevelComplex X (r + 1)).XIsoOfEq
            (by omega : t + ↑r + 1 - 1 = t + ↑(r + 1) - 1)).hom = _
      rw [ih₃, fibrantXIsoOfEq_eq_stemChainModuleCongr X (r + 1)
          (by omega : t + ↑r - 1 + 1 = t + ↑r + 1 - 1),
        fibrantXIsoOfEq_eq_stemChainModuleCongr X (r + 1)
          (by omega : t + ↑r + 1 - 1 = t + ↑(r + 1) - 1)]
      have h₁ := stemChainModuleCongr_comp_eq X
        (by omega : (t + ↑r - 1) - ↑r = (t + ↑r - 1) + 1 - ↑(r + 1))
        (by omega : (t + ↑r - 1) + 1 - ↑(r + 1) = (t + ↑r + 1 - 1) - ↑(r + 1))
      have h₂ := (congrArg (· ≫ _) h₁).trans (stemChainModuleCongr_comp_eq X
        (by omega : (t + ↑r - 1) - ↑r = (t + ↑r + 1 - 1) - ↑(r + 1))
        (by omega : (t + ↑r + 1 - 1) - ↑(r + 1) = (t + ↑(r + 1) - 1) - ↑(r + 1)))
      exact (congrArg _ h₂).trans (stemChainModuleCongr_comp_eq X _ _)

private theorem stemZeroEquiv_comp_stemChainModuleCongr (X : ChainSpectrum.{u} R) (a s : ℤ) (r : ℕ)
    (has : a = s + r)
    (τ : ∀ m : ℕ, ↥((X.level m).X (s + m)) →ₗ[R] ↥((X.level (m + 1)).X (s + ↑(m + 1))))
    (hτ : ∀ m : ℕ, τ m = stemChainStep X s m) :
    (((X.level r).XIsoOfEq has).hom ≫ ModuleCat.ofHom (Module.DirectLimit.of R ℕ
          (fun m ↦ ↥((X.level m).X (s + m))) (stepLinearSystem τ) r) ≫
        ModuleCat.ofHom (stemZeroEquiv X s τ hτ).toLinearMap) ≫
      ModuleCat.ofHom (stemChainModuleCongr X (by omega : s - (0 : ℕ) = a - ↑r)).toLinearMap =
      ((X.level r).XIsoOfEq (by omega : a = (a - ↑r) + ↑r)).hom ≫
        ModuleCat.ofHom (stemChainOf X (a - ↑r) r) := by
  have hlin₁ : (stemZeroEquiv X s τ hτ).toLinearMap.comp (Module.DirectLimit.of R ℕ
        (fun m ↦ ↥((X.level m).X (s + m))) (stepLinearSystem τ) r) =
      (stemChainOf X (s - (0 : ℕ)) r).comp
        (((X.level r).XIsoOfEq (by omega : s + ↑r = (s - (0 : ℕ)) + ↑r)).hom).hom :=
    LinearMap.ext (stemZeroEquiv_of X s τ hτ r)
  have hlin₂ : (stemChainModuleCongr X (by omega : s - (0 : ℕ) = a - ↑r)).toLinearMap.comp
        (stemChainOf X (s - (0 : ℕ)) r) = (stemChainOf X (a - ↑r) r).comp
        (((X.level r).XIsoOfEq (by omega : (s - (0 : ℕ)) + ↑r = (a - ↑r) + ↑r)).hom).hom :=
    LinearMap.ext (stemChainModuleCongr_of X (by omega : s - (0 : ℕ) = a - ↑r) r)
  rw [← ModuleCat.ofHom_comp, hlin₁, ModuleCat.ofHom_comp, ModuleCat.ofHom_hom, assoc, assoc,
    ← ModuleCat.ofHom_comp, hlin₂, ModuleCat.ofHom_comp, ModuleCat.ofHom_hom, ← assoc, ← assoc,
    XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom]

private theorem levelToFibrantZero_comp_iterated (X : ChainSpectrum.{u} R) (t : ℤ) (r : ℕ) :
    stepLinearSystem ((fibrantReplacement X).stemHomologyStep t) 0 r (Nat.zero_le r) ∘ₗ
      (levelToFibrantZeroHomology X t r).hom =
      (HomologicalComplex.homologyMap ((toFibrantReplacement X).app r) (t + r)).hom := by
  let eqHom₀ :=
    (homologyEqIso ((fibrantReplacement X).level 0) (by omega : t = t + (0 : ℕ))).hom
  have hiter_hom : ∀ m : ℕ, stepLinearSystem ((fibrantReplacement X).stemHomologyStep t) 0 m
        (Nat.zero_le m) ∘ₗ
          (((homologyIsoSc' ((fibrantReplacement X).level 0) t).inv ≫ eqHom₀).hom) =
      (ShortComplex.homologyMap (fibrantIteratedBondingScHom X t m) ≫
        (homologyIsoSc' ((fibrantReplacement X).level m) (t + m)).inv).hom := fun m ↦ by
    induction m with
    | zero =>
      rw [stepLinearSystem_self, LinearMap.id_comp]
      have hcat0 : (homologyIsoSc' ((fibrantReplacement X).level 0) t).inv ≫ eqHom₀ =
          ShortComplex.homologyMap (fibrantIteratedBondingScHom X t 0) ≫
            (homologyIsoSc' ((fibrantReplacement X).level 0) (t + (0 : ℕ))).inv := by
        rw [← cancel_mono (homologyIsoSc' ((fibrantReplacement X).level 0) (t + (0 : ℕ))).hom,
          assoc (ShortComplex.homologyMap _), Iso.inv_hom_id, comp_id, assoc]
        exact homologyIsoSc'_inv_comp_homologyEqIso_comp_hom ((fibrantReplacement X).level 0)
          (by omega : t = t + (0 : ℕ))
      ext x; exact congr($(hcat0).hom x)
    | succ m ih =>
      rw [stepLinearSystem_step _ (Nat.zero_le m), LinearMap.comp_assoc, ih, stemHomologyStep_def]
      have heq_m : t + (m : ℤ) + 1 = t + ↑(m + 1) := by omega
      have hmid_m := homologyIsoSc'_inv_comp_homologyEqIso_comp_hom
        ((fibrantReplacement X).level (m + 1)) heq_m
      have hcat_succ : (ShortComplex.homologyMap (fibrantIteratedBondingScHom X t m) ≫
            (homologyIsoSc' ((fibrantReplacement X).level m) (t + m)).inv) ≫
          (fibrantReplacement X).homologyBondingCatMap m (t + m) ≫
          (homologyEqIso ((fibrantReplacement X).level (m + 1)) heq_m).hom =
          ShortComplex.homologyMap (fibrantIteratedBondingScHom X t (m + 1)) ≫
            (homologyIsoSc' ((fibrantReplacement X).level (m + 1)) (t + ↑(m + 1))).inv := by
        rw [← cancel_mono
          (homologyIsoSc' ((fibrantReplacement X).level (m + 1)) (t + ↑(m + 1))).hom,
          homologyBondingCatMap_def]; dsimp only [fibrantIteratedBondingScHom]
        simp only [assoc, Iso.inv_hom_id, comp_id, Iso.inv_hom_id_assoc, hmid_m,
          ← ShortComplex.homologyMap_comp]
      ext x; exact congr($(hcat_succ).hom x)
  obtain ⟨hτ₁, hτ₂, hτ₃⟩ := fibrantIteratedBondingScHom_τ X t r
  have hsc_eq : levelToFibrantZeroScHom X t r ≫ fibrantIteratedBondingScHom X t r =
      (shortComplexFunctor' (ModuleCat.{u} R) (ComplexShape.down ℤ) (t + r + 1) (t + r)
        (t + r - 1)).map ((toFibrantReplacement X).app r) := by
    refine ShortComplex.hom_ext _ _ ?_ ?_ ?_
    · dsimp only [levelToFibrantZeroScHom, ShortComplex.comp_τ₁]; rw [hτ₁]
      exact stemZeroEquiv_comp_stemChainModuleCongr X (t + r + 1) (t + 1) r
        (by omega : t + ↑r + 1 = (t + 1) + ↑r) _ (stemShortComplexStep_τ₁ X t)
    · dsimp only [levelToFibrantZeroScHom, ShortComplex.comp_τ₂]; rw [hτ₂]
      exact stemZeroEquiv_comp_stemChainModuleCongr X (t + r) t r (rfl : t + ↑r = t + ↑r) _
        (stemShortComplexStep_τ₂ X t)
    · dsimp only [levelToFibrantZeroScHom, ShortComplex.comp_τ₃]; rw [hτ₃]
      exact stemZeroEquiv_comp_stemChainModuleCongr X (t + r - 1) (t - 1) r
        (by omega : t + ↑r - 1 = (t - 1) + ↑r) _ (stemShortComplexStep_τ₃ X t)
  have hsplit : (levelToFibrantZeroHomology X t r).hom =
      (((homologyIsoSc' ((fibrantReplacement X).level 0) t).inv ≫ eqHom₀).hom).comp
        (((homologyIsoSc' (X.level r) (t + r)).hom ≫
          ShortComplex.homologyMap (levelToFibrantZeroScHom X t r)).hom) := rfl
  rw [hsplit, ← LinearMap.comp_assoc, hiter_hom r]
  have hcat_final : ((homologyIsoSc' (X.level r) (t + r)).hom ≫
        ShortComplex.homologyMap (levelToFibrantZeroScHom X t r)) ≫
      ShortComplex.homologyMap (fibrantIteratedBondingScHom X t r) ≫
      (homologyIsoSc' ((fibrantReplacement X).level r) (t + r)).inv =
      HomologicalComplex.homologyMap ((toFibrantReplacement X).app r) (t + r) := by
    rw [assoc, ← assoc (ShortComplex.homologyMap (levelToFibrantZeroScHom X t r)),
      ← ShortComplex.homologyMap_comp, hsc_eq,
      homologyMap_shortComplexFunctor'_comp_homologyIsoSc'_inv, ← assoc, Iso.hom_inv_id, id_comp]
  ext x; exact congr($(hcat_final).hom x)

/-- For every `X : ChainSpectrum R`, `toFibrantReplacement X` is a stable weak equivalence. -/
theorem stableWeakEquivalences_toFibrantReplacement (X : ChainSpectrum.{u} R) :
    stableWeakEquivalences R (toFibrantReplacement X) := by
  intro t
  set Ψ : X.stableHomology t →ₗ[R]
      ↥(((fibrantReplacement X).level 0).homology (t + (0 : ℕ))) :=
    Module.DirectLimit.lift R ℕ (fun r : ℕ ↦ ↥((X.level r).homology (t + r)))
      (stepLinearSystem (X.stemHomologyStep t)) (fun r : ℕ ↦ (levelToFibrantZeroHomology X t r).hom)
      (compat_stepLinearSystem _ (levelToFibrantZeroHomology_step X t))
  have hfactor : stableHomologyMap (toFibrantReplacement X) t =
      ((fibrantReplacement X).stableHomologyOf t 0).comp Ψ := by
    ext r x
    have hΨ : Ψ (X.stableHomologyOf t r x) = (levelToFibrantZeroHomology X t r).hom x :=
      Module.DirectLimit.lift_of _ _ _
    change stableHomologyMap (toFibrantReplacement X) t (X.stableHomologyOf t r x) =
      (fibrantReplacement X).stableHomologyOf t 0 (Ψ (X.stableHomologyOf t r x))
    rw [stableHomologyMap_of, hΨ, ← (fibrantReplacement X).stableHomologyOf_stepLinearSystem t
      (Nat.zero_le r)]
    congr 1; exact congr($((levelToFibrantZero_comp_iterated X t r).symm) x)
  rw [hfactor]; exact ((fibrantReplacement X).bijective_stableHomologyOf t 0).comp
    (bijective_stableHomologyToFibrantLevelZero X t)
end FibrantReplacement

section SeparationWitness
variable (R : Type u) [CommRing R]

/-- Finite-level truncation of `constChainSpectrum R` with zero level-`0` chain complex. -/
def positiveLevelTruncatedConst : ChainSpectrum.{u} R where
  level
    | 0 => zeroDiffChainComplex fun _ ↦ ModuleCat.of R PUnit.{u + 1}
    | n + 1 => (constChainSpectrum R).level (n + 1)
  bondingMap
    | 0, _ => 0
    | n + 1, k => (constChainSpectrum R).bondingMap (n + 1) k
  comm_d
    | 0, _ => by rw [zeroDiffChainComplex_d, Limits.zero_comp, Limits.zero_comp]
    | n + 1, k => (constChainSpectrum R).comm_d (n + 1) k

/-- Level `0` of `positiveLevelTruncatedConst R` is the zero chain complex. -/
@[simp, grind =] theorem positiveLevelTruncatedConst_level_zero :
    (positiveLevelTruncatedConst R).level 0 =
      zeroDiffChainComplex fun _ ↦ ModuleCat.of R PUnit.{u + 1} := rfl

/-- Level `n + 1` of `positiveLevelTruncatedConst R` agrees with
`(constChainSpectrum R).level (n + 1)`. -/
@[simp, grind =] theorem positiveLevelTruncatedConst_level_succ (n : ℕ) :
    (positiveLevelTruncatedConst R).level (n + 1) = (constChainSpectrum R).level (n + 1) := rfl

/-- The level-`0` bonding map of `positiveLevelTruncatedConst R` in degree `k` is zero. -/
@[simp, grind =] theorem positiveLevelTruncatedConst_bondingMap_zero (k : ℤ) :
    (positiveLevelTruncatedConst R).bondingMap 0 k = 0 := rfl

/-- The level-`(n + 1)` bonding map of `positiveLevelTruncatedConst R` agrees with
`constChainSpectrum R`. -/
@[simp, grind =] theorem positiveLevelTruncatedConst_bondingMap_succ (n : ℕ) (k : ℤ) :
    (positiveLevelTruncatedConst R).bondingMap (n + 1) k =
      (constChainSpectrum R).bondingMap (n + 1) k := rfl

/-- Over `[Nontrivial R]`, `positiveLevelTruncatedConst R` is not $\Omega$-fibrant, its fibrant
replacement is $\Omega$-fibrant, and `toFibrantReplacement` is a non-iso stable weak equivalence. -/
theorem not_isOmegaFibrant_positiveLevelTruncatedConst_and_fibrantReplacement [Nontrivial R] :
    ¬ (positiveLevelTruncatedConst R).IsOmegaFibrant ∧
      (fibrantReplacement (positiveLevelTruncatedConst R)).IsOmegaFibrant ∧
      stableWeakEquivalences R (toFibrantReplacement (positiveLevelTruncatedConst R)) ∧
      ¬ IsIso (toFibrantReplacement (positiveLevelTruncatedConst R)) := by
  have hsub₀ : Subsingleton ↥(((positiveLevelTruncatedConst R).level 0).homology 0) :=
    have : Subsingleton ↥(((positiveLevelTruncatedConst R).level 0).X 0) := inferInstanceAs
      (Subsingleton PUnit.{u + 1})
    subsingleton_homology_of_subsingleton_X ((positiveLevelTruncatedConst R).level 0) 0
  have hnontriv₁ : Nontrivial ↥(((positiveLevelTruncatedConst R).level 1).homology 1) := by
    rw [positiveLevelTruncatedConst_level_succ, constChainSpectrum_level]
    have : Nontrivial ↥((zeroDiffChainComplex fun _ : ℤ ↦ ModuleCat.of R R).X 1) := ‹Nontrivial R›
    exact (homologyEquivOfZeroDiff (zeroDiffChainComplex fun _ : ℤ ↦ ModuleCat.of R R) 1
      (zeroDiffChainComplex_d _ _ _) (zeroDiffChainComplex_d _ _ _)).toEquiv.nontrivial
  have hnot_fib : ¬ (positiveLevelTruncatedConst R).IsOmegaFibrant := by
    intro hfib; have hbij := hfib.bijective_homologyBondingMap 0 0
    obtain ⟨a, b, hab⟩ := hnontriv₁; obtain ⟨x, rfl⟩ := hbij.2 a
    obtain ⟨y, rfl⟩ := hbij.2 b; exact hab (congrArg _ (hsub₀.elim x y))
  refine ⟨hnot_fib, inferInstance,
    stableWeakEquivalences_toFibrantReplacement (positiveLevelTruncatedConst R), fun hiso ↦
    hnot_fib ((isOmegaFibrant_congr
      (asIso (toFibrantReplacement (positiveLevelTruncatedConst R)))).mpr inferInstance)⟩
end SeparationWitness
end AlgebraicTopology.ChainSpectrum
