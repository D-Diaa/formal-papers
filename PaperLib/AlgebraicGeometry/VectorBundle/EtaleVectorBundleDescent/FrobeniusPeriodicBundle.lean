module

public import PaperLib.AlgebraicGeometry.VectorBundle.EtaleVectorBundleDescent.FixedRankBundle
public import PaperLib.AlgebraicGeometry.Picard.Ample
public import PaperLib.RepresentationTheory.LinearGroup.FrobeniusLang
public import TauCeti.AlgebraicGeometry.Frobenius.Iterate

import TauCeti.AlgebraicGeometry.LineBundle.LocalBasis

/-!
# Absolute Frobenius Pullback and Frobenius Periodicity of Vector Bundles

On a scheme $X$ in prime characteristic $p$, this module develops the $p$-th power law for absolute
Frobenius pullback on invertible sheaves and the Picard group, Frobenius periodicity and minimal
Frobenius periods on fixed-rank vector bundle classes $\mathrm{Vect}_r(X)$, restriction of absolute
Frobenius pullback to étale-trivializable bundles, twisting-sheaf periodicity witnesses on
$\mathbb{P}^1_k$, and the entrywise $p^n$-th power action of $n$-fold absolute Frobenius pullback
on automorphisms of free bundles $\mathcal{O}_X^{\oplus r}$:

* `PaperLib.AlgebraicGeometry.InvertibleSheaf.frobeniusPullbackIso`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.pullback_frobenius`, and
  `PaperLib.AlgebraicGeometry.VectorBundleClass.rankOneEquivPicard_iterate_frobeniusPullback`:
  the canonical isomorphism $F_X^* \mathcal{L} \cong \mathcal{L}^{\otimes p}$ in characteristic $p$
  and the iterated $p^n$-power law on $\mathrm{Vect}_1(X) \simeq \mathrm{Pic}(X)$.
* `PaperLib.AlgebraicGeometry.VectorBundleClass.frobeniusPullback`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.IsFrobeniusPeriodicAt`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.IsFrobeniusPeriodic`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.minimalFrobeniusPeriod`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.periodDividingSet`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.exactPeriodSet`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.periodDividingCount`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.exactPeriodCount`, restriction to
  `etaleTrivializableSet`, and twisting-sheaf periodicity witnesses on $\mathbb{P}^1_k$.
* `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank` matrix equivariance
  (`freeAutMulEquivGL_pullbackFreeAutHom_iterateFrobenius`): iterated absolute Frobenius pullback
  acts on $\mathrm{Aut}_{\mathcal{O}_X}(\mathcal{O}_X^{\oplus r})
  \cong \mathrm{GL}_r(\Gamma(X, \mathcal{O}_X))$ as the entrywise $p^n$-power Frobenius
  endomorphism.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicGeometry.InvertibleSheaf.frobeniusPullbackIso`: canonical isomorphism
  $F_X^* \mathcal{L} \cong \mathcal{L}^{\otimes p}$ for an invertible sheaf in characteristic $p$.
* `PaperLib.AlgebraicGeometry.VectorBundleClass.frobeniusPullback`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.IsFrobeniusPeriodicAt`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.IsFrobeniusPeriodic`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.minimalFrobeniusPeriod`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.periodDividingSet`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.exactPeriodSet`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.periodDividingCount`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.exactPeriodCount`,
  `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.IsFrobeniusPeriodicAt`,
  `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.IsFrobeniusPeriodic`: Frobenius
  periodicity invariants and predicates for fixed-rank vector bundles and classes.
* `PaperLib.AlgebraicGeometry.VectorBundleClass.etaleTrivializableFrobeniusMap`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.etaleTrivializablePeriodDividingEquiv`:
  restriction of Frobenius pullback to étale-trivializable bundles.
* `PaperLib.AlgebraicGeometry.projectiveLine.twistingSheafClass`: rank-one twisting-sheaf
  classes $[\mathcal{O}_{\mathbb{P}^1_k}(d)]$ on $\mathbb{P}^1_k$.

## Main results

* `PaperLib.AlgebraicGeometry.LineBundleClass.pullback_frobenius`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.iterate_pullback_frobenius`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.pullback_iterateFrobenius`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.rankOneEquivPicard_frobeniusPullback`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.rankOneEquivPicard_iterate_frobeniusPullback`:
  $p$-th and $p^n$-th power laws on $\mathrm{Pic}(X)$ and $\mathrm{Vect}_1(X)$.
* `PaperLib.AlgebraicGeometry.VectorBundleClass.IsEtaleTrivializable.frobeniusPullback`,
  `PaperLib.AlgebraicGeometry.projectiveLine.iterate_frobeniusPullback_twistingSheafClass`,
  `PaperLib.AlgebraicGeometry.projectiveLine.not_isFrobeniusPeriodic_twistingSheafClass`,
  `PaperLib.AlgebraicGeometry.projectiveLine.minimalFrobeniusPeriod_twistingSheafClass_zero`:
  étale-trivializable Frobenius permanence and $\mathbb{P}^1_k$ periodicity witnesses.
* `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank`
  (`freeAutMulEquivGL_pullbackFreeAutHom_iterateFrobenius`):
  Frobenius equivariance of free-bundle automorphism matrix coordinates.

## References

* [H. Lange and U. Stuhler, *Vektorbündel auf Kurven und Darstellungen der algebraischen
  Fundamentalgruppe*][lange_stuhler_1977], Mathematische Zeitschrift **156** (1977), 73–83,
  doi:10.1007/bf01215129.
* [N. M. Katz, *p-adic properties of modular schemes and modular forms*][katz_2006], Modular
  Functions of One Variable III, Springer (2006), doi:10.1007/bfb0060523.
* [R. Hartshorne, *Algebraic Geometry*][hartshorne_1977], Graduate Texts in Mathematics **52**,
  Springer (1977), doi:10.1007/978-1-4757-3849-0.
* [J. S. Milne, *Étale Cohomology*][milne_1980], Princeton Mathematical Series **33**,
  Princeton University Press (1980), doi:10.1515/9781400883981.
-/

public section

open CategoryTheory Opposite TopologicalSpace Matrix
open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry

universe u

noncomputable section

/-! ### 1. Absolute Frobenius pullback power law on the Picard group -/

namespace InvertibleSheaf

open TauCeti.AlgebraicGeometry.InvertibleSheaf

section FrobeniusPicard

variable {X : Scheme.{u}}

private lemma npowSection_smul (L : InvertibleSheaf X) (k : ℕ) (U : X.Opens) (r : Γ(X, U))
    (s : Γ(L.obj, U)) :
    L.npowSection k U (r • s) = (r ^ k) • L.npowSection k U s := by
  induction k with
  | zero =>
    rw [npowSection_zero, npowSection_zero, pow_zero]
    exact (one_smul Γ(X, U) _).symm
  | succ k ih =>
    rw [npowSection_succ, npowSection_succ, ih, tmulSection_smul_left, tmulSection_smul_right,
      smul_smul, pow_succ]
    rfl

private lemma npowSection_prime_add (L : InvertibleSheaf X) (p : ℕ) [hp : Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (U : X.Opens) (s₁ s₂ : Γ(L.obj, U)) :
    L.npowSection p U (s₁ + s₂) = L.npowSection p U s₁ + L.npowSection p U s₂ := by
  let S := L.npow p
  have hloc (x : U) : ∃ (V : X.Opens) (_hxV : (x : X) ∈ V) (j : V ⟶ U),
      S.obj.presheaf.map j.op (L.npowSection p U (s₁ + s₂)) =
        S.obj.presheaf.map j.op (L.npowSection p U s₁ + L.npowSection p U s₂) := by
    obtain ⟨W, t, hxW⟩ := Scheme.Modules.exists_mem_trivialization L.obj x.1
    let j : U ⊓ W ⟶ U := homOfLE inf_le_left
    let i : U ⊓ W ⟶ W := homOfLE inf_le_right
    obtain ⟨r₁, hr₁, -⟩ := Scheme.Modules.existsUnique_eq_smul_map_trivializationGenerator
      L.obj t i (L.obj.presheaf.map j.op s₁)
    obtain ⟨r₂, hr₂, -⟩ := Scheme.Modules.existsUnique_eq_smul_map_trivializationGenerator
      L.obj t i (L.obj.presheaf.map j.op s₂)
    refine ⟨U ⊓ W, ⟨x.2, hxW⟩, j, ?_⟩
    rw [map_add, L.map_npowSection p j, L.map_npowSection p j, L.map_npowSection p j,
      map_add, hr₁, hr₂, ← add_smul, npowSection_smul, npowSection_smul, npowSection_smul,
      ← add_smul]
    congr 1
    have hpU : (p : Γ(X, U ⊓ W)) = 0 := Scheme.natCast_app_eq_zero hX (U ⊓ W)
    simpa [hpU] using add_pow_prime_eq hp.out r₁ r₂
  choose V hxV j hj using hloc
  refine TopCat.Presheaf.section_ext
    (⟨S.obj.presheaf, S.obj.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X) U _ _ fun x hx ↦ ?_
  have h1 := TopCat.Presheaf.germ_res_apply S.obj.presheaf (j ⟨x, hx⟩) x (hxV ⟨x, hx⟩)
    (L.npowSection p U (s₁ + s₂))
  have h2 := TopCat.Presheaf.germ_res_apply S.obj.presheaf (j ⟨x, hx⟩) x (hxV ⟨x, hx⟩)
    (L.npowSection p U s₁ + L.npowSection p U s₂)
  rw [← h1, ← h2, hj ⟨x, hx⟩]

private lemma npowSection_prime_zero (L : InvertibleSheaf X) (p : ℕ) [hp : Fact p.Prime]
    (U : X.Opens) : L.npowSection p U 0 = 0 := by
  have h := npowSection_smul L p U (0 : Γ(X, U)) 0
  rw [zero_smul, zero_pow hp.out.ne_zero, zero_smul] at h
  exact h

/-- Canonical isomorphism $F_X^* \mathcal{L} \cong \mathcal{L}^{\otimes p}$ of invertible sheaves
on a scheme $X$ in which the prime $p$ vanishes globally. -/
def frobeniusPullbackIso (L : InvertibleSheaf X) (p : ℕ) [hp : Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) :
    (pullback (X.frobenius p hX)).obj L ≅ L.npow p := by
  set f := X.frobenius p hX
  let P : SheafOfModules X.ringCatSheaf := (Scheme.Modules.pushforward f).obj (L.npow p).obj
  let L0 : SheafOfModules X.ringCatSheaf := L.obj
  let ψApp (V : X.Opens) : Γ(L.obj, V) ⟶ Γ((L.npow p).obj, f ⁻¹ᵁ V) :=
    AddCommGrpCat.ofHom
      { toFun s := (L.npow p).obj.presheaf.map
          (eqToHom (Scheme.frobenius_preimage hX V)).op (L.npowSection p V s)
        map_zero' := (congrArg _ (npowSection_prime_zero L p V)).trans
          (map_zero ((L.npow p).obj.presheaf.map
            (eqToHom (Scheme.frobenius_preimage hX V)).op).hom)
        map_add' s₁ s₂ := (congrArg _ (npowSection_prime_add L p hX V s₁ s₂)).trans
          (map_add ((L.npow p).obj.presheaf.map
            (eqToHom (Scheme.frobenius_preimage hX V)).op).hom _ _) }
  let ψ : L.obj ⟶ (Scheme.Modules.pushforward f).obj (L.npow p).obj :=
    ⟨PresheafOfModules.homMk (M₁ := L0.val) (M₂ := P.val)
      { app U := ψApp U.unop
        naturality U V i := by
          ext (s : Γ(L.obj, U.unop))
          change (L.npow p).obj.presheaf.map _
              (L.npowSection p V.unop (L.obj.presheaf.map i.unop.op s)) =
            (L.npow p).obj.presheaf.map ((Opens.map f.base).map i.unop).op
              ((L.npow p).obj.presheaf.map _ (L.npowSection p U.unop s))
          rw [← L.map_npowSection p i.unop s, ← ConcreteCategory.comp_apply,
            ← ConcreteCategory.comp_apply, ← (L.npow p).obj.presheaf.map_comp,
            ← (L.npow p).obj.presheaf.map_comp]
          congr 2 }
      fun U r s ↦ by
        let r' : Γ(X, U.unop) := r
        let s' : Γ(L.obj, U.unop) := s
        have hpre : f ⁻¹ᵁ U.unop = U.unop := Scheme.frobenius_preimage hX U.unop
        change (L.npow p).obj.presheaf.map (eqToHom hpre).op (L.npowSection p U.unop (r' • s')) =
          (f.app U.unop r') •
            (L.npow p).obj.presheaf.map (eqToHom hpre).op (L.npowSection p U.unop s')
        rw [npowSection_smul L p U.unop r' s', Scheme.Modules.map_smul]
        congr 1
        rw [Scheme.Hom.app_eq_appLE, Scheme.frobenius_appLE_apply, map_pow]
        rfl⟩
  let φ : (Scheme.Modules.pullback f).obj L.obj ⟶ (L.npow p).obj :=
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv L.obj (L.npow p).obj).symm ψ
  have happ (U : X.Opens) (s : Γ(L.obj, U)) :
      φ.app U (f.pullbackSectionsLE L.obj U U (Scheme.frobenius_preimage hX U).symm.le s) =
        L.npowSection p U s := by
    have h := Adjunction.homEquiv_unit (Scheme.Modules.pullbackPushforwardAdjunction f)
      L.obj (L.npow p).obj φ
    have h' : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ φ = ψ :=
      Equiv.apply_symm_apply _ _
    rw [h'] at h
    have hu := congrArg (fun α : L.obj ⟶ _ ↦ α.app U s) h.symm
    have hψ : ψ.app U s = (L.npow p).obj.presheaf.map
        (eqToHom (show f ⁻¹ᵁ U = U from Scheme.frobenius_preimage hX U)).op
          (L.npowSection p U s) := rfl
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.pushforward_map_app, ← Scheme.Hom.pullbackSections_apply, hψ] at hu
    have hnat := φ.mapPresheaf.naturality_apply
      (homOfLE (show U ≤ f ⁻¹ᵁ U from (Scheme.frobenius_preimage hX U).symm.le)).op
      (f.pullbackSections L.obj U s)
    dsimp only [Scheme.Modules.mapPresheaf_app, Opposite.unop_op] at hnat
    refine (Scheme.Hom.pullbackSectionsLE_apply f L.obj U U _ s ▸ hnat).trans ?_
    refine (congrArg ((L.npow p).obj.presheaf.map (homOfLE _).op) hu).trans ?_
    have hid : homOfLE (show U ≤ f ⁻¹ᵁ U from (Scheme.frobenius_preimage hX U).symm.le) ≫
        eqToHom (show f ⁻¹ᵁ U = U from Scheme.frobenius_preimage hX U) = 𝟙 U :=
      Subsingleton.elim _ _
    rw [← ConcreteCategory.comp_apply, ← (L.npow p).obj.presheaf.map_comp,
      ← op_comp, hid, op_id, (L.npow p).obj.presheaf.map_id, ConcreteCategory.id_apply]
  have hIso : IsIso φ := by
    refine Scheme.Modules.isIso_of_forall_exists_bijective_smul φ fun x ↦ ?_
    obtain ⟨V, t, hxV⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
    let gen := Scheme.Modules.trivializationGenerator L.obj t
    refine ⟨V, hxV, f.pullbackSectionsLE L.obj V V (Scheme.frobenius_preimage hX V).symm.le gen,
      fun W i ↦ ?_⟩
    rw [happ V gen]
    have hnv : (L.npow p).obj.nonvanishingLocus (L.npowSection p V gen) = V := by
      rw [L.nonvanishingLocus_npowSection_of_pos hp.out.pos,
        Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    simpa using (Scheme.Modules.le_nonvanishingLocus_iff (L.npowSection p V gen) (𝟙 V)).mp
      hnv.symm.le W i
  exact ObjectProperty.isoMk (SheafOfModules.isInvertible X)
    (eqToIso (pullback_obj_obj f L) ≪≫ @asIso _ _ _ _ φ hIso)

end FrobeniusPicard

end InvertibleSheaf

namespace LineBundleClass

open TauCeti.AlgebraicGeometry.LineBundleClass

variable {X : Scheme.{u}}

/-- On any scheme $X$ of characteristic $p$, pullback along the absolute Frobenius $F_X : X \to X$
acts on the Picard group $\mathrm{Pic}(X)$ by raising classes to the $p$-th power. -/
@[simp, grind =]
theorem pullback_frobenius {p : ℕ} [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (a : LineBundleClass X) :
    pullback (X.frobenius p hX) a = a ^ p := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  rw [pullback_mk, ← L.mk_npow p, mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible X).ι.mapIso (InvertibleSheaf.frobeniusPullbackIso L p hX)⟩

/-- Iterating absolute Frobenius pullback $n$ times on $\mathrm{Pic}(X)$ raises every line-bundle
class to its $p^n$-th power. -/
@[simp, grind =]
theorem iterate_pullback_frobenius (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ)
    (a : LineBundleClass X) :
    (pullback (X.frobenius p hX))^[n] a = a ^ (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pullback_frobenius, ← pow_mul, Nat.pow_succ]

/-- Pulling back along the $n$-fold absolute Frobenius $F_X^n : X \to X$ raises every line-bundle
class in $\mathrm{Pic}(X)$ to its $p^n$-th power. -/
@[simp, grind =]
theorem pullback_iterateFrobenius {p : ℕ} [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ)
    (a : LineBundleClass X) :
    pullback (X.iterateFrobenius p hX n) a = a ^ (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Scheme.iterateFrobenius_succ, ← pullback_comp, pullback_frobenius,
      ← pullbackHom_apply, map_pow, pullbackHom_apply, ih, ← pow_mul, Nat.pow_succ]

end LineBundleClass

/-! ### 2. Frobenius periodicity and minimal periods of fixed-rank vector bundles -/

namespace VectorBundleClass

section FrobeniusPeriodicity

variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) (r : ℕ)

/-- Single-step absolute Frobenius pullback $\mathrm{Frob}_X^* \coloneqq F_X^* :
\mathrm{Vect}_r(X) \to \mathrm{Vect}_r(X)$ on isomorphism classes of rank-$r$ vector bundles. -/
@[expose]
def frobeniusPullback : VectorBundleClass X r → VectorBundleClass X r :=
  pullback (X.frobenius p hX)

/-- Defining formula for `VectorBundleClass.frobeniusPullback`. -/
theorem frobeniusPullback_def (c : VectorBundleClass X r) :
    frobeniusPullback X p hX r c = c.pullback (X.frobenius p hX) :=
  rfl

/-- Frobenius pullback of `mk E` is the class of `(FixedRank.pullback (X.frobenius p hX)).obj E`. -/
@[simp, grind =]
theorem frobeniusPullback_mk (E : FiniteLocallyFreeSheaf.FixedRank X r) :
    frobeniusPullback X p hX r (mk E) =
      mk ((FiniteLocallyFreeSheaf.FixedRank.pullback (X.frobenius p hX)).obj E) :=
  rfl

/-- Frobenius pullback fixes the trivial bundle class `1`. -/
@[simp, grind =]
theorem frobeniusPullback_one : frobeniusPullback X p hX r 1 = 1 :=
  pullback_one (X.frobenius p hX)

/-- The $n$-th iterate of `frobeniusPullback` coincides with pullback along the $n$-fold absolute
Frobenius $F_X^n : X \to X$. -/
theorem iterate_frobeniusPullback_eq_pullback_iterateFrobenius (n : ℕ) :
    (frobeniusPullback X p hX r)^[n] = pullback (X.iterateFrobenius p hX n) := by
  funext c
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Scheme.iterateFrobenius_succ, ← pullback_comp, ← ih]
    rfl

/-- The `n`-th iterate of `frobeniusPullback` equals pullback along `X.iterateFrobenius p hX n`. -/
@[simp, grind =]
theorem iterate_frobeniusPullback_apply (n : ℕ) (c : VectorBundleClass X r) :
    (frobeniusPullback X p hX r)^[n] c = c.pullback (X.iterateFrobenius p hX n) :=
  congrFun (iterate_frobeniusPullback_eq_pullback_iterateFrobenius X p hX r n) c

/-- Under $\Phi_{\mathrm{Pic}, X} : \mathrm{Vect}_1(X) \xrightarrow{\sim} \mathrm{Pic}(X)$,
`frobeniusPullback` acts as the $p$-th power map. -/
@[simp, grind =]
theorem rankOneEquivPicard_frobeniusPullback (c : VectorBundleClass X 1) :
    rankOneEquivPicard X (frobeniusPullback X p hX 1 c) = (rankOneEquivPicard X c) ^ p := by
  rw [frobeniusPullback_def, rankOneEquivPicard_pullback, LineBundleClass.pullback_frobenius]

/-- Under $\Phi_{\mathrm{Pic}, X} : \mathrm{Vect}_1(X) \xrightarrow{\sim} \mathrm{Pic}(X)$, the
$n$-fold iterated Frobenius pullback acts as the $p^n$-th power map. -/
theorem rankOneEquivPicard_iterate_frobeniusPullback (n : ℕ) (c : VectorBundleClass X 1) :
    rankOneEquivPicard X ((frobeniusPullback X p hX 1)^[n] c) =
      (rankOneEquivPicard X c) ^ (p ^ n) := by
  rw [iterate_frobeniusPullback_apply, rankOneEquivPicard_pullback,
    LineBundleClass.pullback_iterateFrobenius]

variable {X r} in
/-- A vector bundle class $c \in \mathrm{Vect}_r(X)$ is **Frobenius-periodic at $n$** if $n > 0$
and $(\mathrm{Frob}_X^*)^{[n]}(c) = c$. -/
@[expose]
def IsFrobeniusPeriodicAt (n : ℕ) (c : VectorBundleClass X r) : Prop :=
  0 < n ∧ Function.IsPeriodicPt (frobeniusPullback X p hX r) n c

variable {X r} in
/-- Defining formula for `VectorBundleClass.IsFrobeniusPeriodicAt`. -/
theorem isFrobeniusPeriodicAt_def (n : ℕ) (c : VectorBundleClass X r) :
    c.IsFrobeniusPeriodicAt p hX n =
      (0 < n ∧ Function.IsPeriodicPt (frobeniusPullback X p hX r) n c) :=
  rfl

variable {X r} in
/-- Characterization of `c.IsFrobeniusPeriodicAt p hX n` via `X.iterateFrobenius p hX n`. -/
@[simp, grind =]
theorem isFrobeniusPeriodicAt_iff {n : ℕ} {c : VectorBundleClass X r} :
    c.IsFrobeniusPeriodicAt p hX n ↔
      0 < n ∧ c.pullback (X.iterateFrobenius p hX n) = c := by
  rw [IsFrobeniusPeriodicAt, Function.IsPeriodicPt, Function.IsFixedPt,
    iterate_frobeniusPullback_apply]

variable {X r} in
/-- A vector bundle class $c \in \mathrm{Vect}_r(X)$ is **Frobenius-periodic** if it is
Frobenius-periodic at some $n > 0$. -/
@[expose]
def IsFrobeniusPeriodic (c : VectorBundleClass X r) : Prop :=
  ∃ n : ℕ, c.IsFrobeniusPeriodicAt p hX n

variable {X r} in
/-- Defining formula for `VectorBundleClass.IsFrobeniusPeriodic`. -/
theorem isFrobeniusPeriodic_def (c : VectorBundleClass X r) :
    c.IsFrobeniusPeriodic p hX = ∃ n : ℕ, c.IsFrobeniusPeriodicAt p hX n :=
  rfl

variable {X r} in
/-- Characterization of `c.IsFrobeniusPeriodic p hX` via existence of a positive period `n`. -/
@[grind =]
theorem isFrobeniusPeriodic_iff {c : VectorBundleClass X r} :
    c.IsFrobeniusPeriodic p hX ↔
      ∃ n > 0, c.pullback (X.iterateFrobenius p hX n) = c := by
  simp [IsFrobeniusPeriodic]

variable {X r} in
/-- Minimal Frobenius period $\mathrm{per}_p(c) \in \mathbb{N}$ of $c \in \mathrm{Vect}_r(X)$ under
`frobeniusPullback X p hX r` (equal to $0$ when $c$ is not Frobenius-periodic). -/
@[expose]
def minimalFrobeniusPeriod (c : VectorBundleClass X r) : ℕ :=
  Function.minimalPeriod (frobeniusPullback X p hX r) c

variable {X r} in
/-- Defining formula for `VectorBundleClass.minimalFrobeniusPeriod`. -/
theorem minimalFrobeniusPeriod_def (c : VectorBundleClass X r) :
    c.minimalFrobeniusPeriod p hX = Function.minimalPeriod (frobeniusPullback X p hX r) c :=
  rfl

variable {X r} in
/-- `minimalFrobeniusPeriod` is positive iff `c` is Frobenius-periodic. -/
@[simp, grind =]
theorem minimalFrobeniusPeriod_pos_iff {c : VectorBundleClass X r} :
    0 < c.minimalFrobeniusPeriod p hX ↔ c.IsFrobeniusPeriodic p hX := by
  rw [minimalFrobeniusPeriod, Function.minimalPeriod_pos_iff_mem_periodicPts]
  simp [IsFrobeniusPeriodic, IsFrobeniusPeriodicAt, Function.mem_periodicPts]

variable {X r} in
/-- `minimalFrobeniusPeriod` equals `1` iff `c` is fixed by a single Frobenius pullback. -/
@[simp, grind =]
theorem minimalFrobeniusPeriod_eq_one_iff {c : VectorBundleClass X r} :
    c.minimalFrobeniusPeriod p hX = 1 ↔ c.pullback (X.frobenius p hX) = c := by
  rw [minimalFrobeniusPeriod, Function.minimalPeriod_eq_one_iff_isFixedPt, Function.IsFixedPt,
    frobeniusPullback_def]

/-- The period-dividing bundle set $\mathrm{Vect}_r^{\mid n}(X, p) =
\{ c \in \mathrm{Vect}_r(X) : (\mathrm{Frob}_X^*)^{[n]}(c) = c \}$. -/
@[expose]
def periodDividingSet (n : ℕ) : Set (VectorBundleClass X r) :=
  {c | (frobeniusPullback X p hX r)^[n] c = c}

/-- Defining formula for `VectorBundleClass.periodDividingSet`. -/
theorem periodDividingSet_def (n : ℕ) :
    periodDividingSet X p hX r n = {c | (frobeniusPullback X p hX r)^[n] c = c} :=
  rfl

/-- Membership in `periodDividingSet X p hX r n` is invariance under `X.iterateFrobenius p hX n`. -/
@[simp, grind =]
theorem mem_periodDividingSet_iff {n : ℕ} {c : VectorBundleClass X r} :
    c ∈ periodDividingSet X p hX r n ↔ c.pullback (X.iterateFrobenius p hX n) = c := by
  simp [periodDividingSet]

/-- The exact-period bundle set $\mathrm{Vect}_r^{= n}(X, p) =
\{ c \in \mathrm{Vect}_r(X) : n > 0 \text{ and } \mathrm{per}_p(c) = n \}$. -/
@[expose]
def exactPeriodSet (n : ℕ) : Set (VectorBundleClass X r) :=
  {c | 0 < n ∧ c.minimalFrobeniusPeriod p hX = n}

/-- Defining formula for `VectorBundleClass.exactPeriodSet`. -/
theorem exactPeriodSet_def (n : ℕ) :
    exactPeriodSet X p hX r n = {c | 0 < n ∧ c.minimalFrobeniusPeriod p hX = n} :=
  rfl

/-- Membership in `exactPeriodSet X p hX r n` is `0 < n ∧ c.minimalFrobeniusPeriod p hX = n`. -/
@[simp, grind =]
theorem mem_exactPeriodSet_iff {n : ℕ} {c : VectorBundleClass X r} :
    c ∈ exactPeriodSet X p hX r n ↔ 0 < n ∧ c.minimalFrobeniusPeriod p hX = n :=
  Iff.rfl

/-- The exact-period bundle set at `n = 0` is empty. -/
@[simp, grind =]
theorem exactPeriodSet_zero : exactPeriodSet X p hX r 0 = ∅ := by
  ext c; simp

/-- Cardinality $N_r^{\mid n}(X, p)$ of `periodDividingSet X p hX r n` via `Nat.card` ($0$ when
infinite). -/
@[expose]
def periodDividingCount (n : ℕ) : ℕ :=
  Nat.card (periodDividingSet X p hX r n)

/-- Defining formula for `VectorBundleClass.periodDividingCount`. -/
theorem periodDividingCount_def (n : ℕ) :
    periodDividingCount X p hX r n = Nat.card (periodDividingSet X p hX r n) :=
  rfl

/-- Cardinality $N_r^{= n}(X, p)$ of `exactPeriodSet X p hX r n` via `Nat.card` ($0$ when
infinite). -/
@[expose]
def exactPeriodCount (n : ℕ) : ℕ :=
  Nat.card (exactPeriodSet X p hX r n)

/-- Defining formula for `VectorBundleClass.exactPeriodCount`. -/
theorem exactPeriodCount_def (n : ℕ) :
    exactPeriodCount X p hX r n = Nat.card (exactPeriodSet X p hX r n) :=
  rfl

/-- The exact-period bundle count at `n = 0` vanishes. -/
@[simp, grind =]
theorem exactPeriodCount_zero : exactPeriodCount X p hX r 0 = 0 := by
  simp [exactPeriodCount_def]

end FrobeniusPeriodicity

end VectorBundleClass

namespace FiniteLocallyFreeSheaf.FixedRank

open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (FixedRank)
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

section FrobeniusPeriodicity

variable {X : Scheme.{u}} {r : ℕ} (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)

/-- A fixed-rank vector bundle $\mathcal{E} \in \mathbf{Vect}_r(X)$ is **Frobenius-periodic at
$n$** if $n > 0$ and $(F_X^n)^* \mathcal{E} \cong \mathcal{E}$. -/
@[expose]
def IsFrobeniusPeriodicAt (n : ℕ) (E : FixedRank X r) : Prop :=
  0 < n ∧ Nonempty ((pullback (X.iterateFrobenius p hX n)).obj E ≅ E)

/-- Defining formula for `FixedRank.IsFrobeniusPeriodicAt`. -/
theorem isFrobeniusPeriodicAt_def (n : ℕ) (E : FixedRank X r) :
    IsFrobeniusPeriodicAt p hX n E =
      (0 < n ∧ Nonempty ((pullback (X.iterateFrobenius p hX n)).obj E ≅ E)) :=
  rfl

/-- Characterization of `FixedRank.IsFrobeniusPeriodicAt` via an `n`-fold Frobenius isomorphism. -/
@[simp, grind =]
theorem isFrobeniusPeriodicAt_iff {n : ℕ} {E : FixedRank X r} :
    IsFrobeniusPeriodicAt p hX n E ↔
      0 < n ∧ Nonempty ((pullback (X.iterateFrobenius p hX n)).obj E ≅ E) :=
  Iff.rfl

/-- `mk E` is Frobenius-periodic at `n` iff the representative bundle `E` is. -/
theorem isFrobeniusPeriodicAt_mk_iff {n : ℕ} {E : FixedRank X r} :
    (VectorBundleClass.mk E).IsFrobeniusPeriodicAt p hX n ↔
      IsFrobeniusPeriodicAt p hX n E := by
  simp

/-- A fixed-rank vector bundle $\mathcal{E} \in \mathbf{Vect}_r(X)$ is **Frobenius-periodic** if it
is Frobenius-periodic at some $n > 0$. -/
@[expose]
def IsFrobeniusPeriodic (E : FixedRank X r) : Prop :=
  ∃ n : ℕ, IsFrobeniusPeriodicAt p hX n E

/-- Defining formula for `FixedRank.IsFrobeniusPeriodic`. -/
theorem isFrobeniusPeriodic_def (E : FixedRank X r) :
    IsFrobeniusPeriodic p hX E = ∃ n : ℕ, IsFrobeniusPeriodicAt p hX n E :=
  rfl

/-- Characterization of `FixedRank.IsFrobeniusPeriodic` via existence of a positive period `n`. -/
@[grind =]
theorem isFrobeniusPeriodic_iff {E : FixedRank X r} :
    IsFrobeniusPeriodic p hX E ↔
      ∃ n > 0, Nonempty ((pullback (X.iterateFrobenius p hX n)).obj E ≅ E) := by
  simp [IsFrobeniusPeriodic]

/-- `mk E` is Frobenius-periodic iff the representative bundle `E` is. -/
theorem isFrobeniusPeriodic_mk_iff {E : FixedRank X r} :
    (VectorBundleClass.mk E).IsFrobeniusPeriodic p hX ↔ IsFrobeniusPeriodic p hX E := by
  simp [VectorBundleClass.isFrobeniusPeriodic_iff, isFrobeniusPeriodic_iff]

end FrobeniusPeriodicity

end FiniteLocallyFreeSheaf.FixedRank


/-! ### 3. Étale-trivializable Frobenius restriction and projective-line periodicity witnesses -/

namespace VectorBundleClass

section EtaleFrobeniusRestriction

variable {X : Scheme.{u}} {r : ℕ}

/-- In characteristic $p$, absolute Frobenius pullback preserves étale trivializability. -/
theorem IsEtaleTrivializable.frobeniusPullback (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    {c : VectorBundleClass X r} (hc : c.IsEtaleTrivializable) :
    (frobeniusPullback X p hX r c).IsEtaleTrivializable :=
  hc.pullback (X.frobenius p hX)

/-- Restriction of `frobeniusPullback X p hX r` to the étale-trivializable subset
$\mathrm{Vect}_r^{\mathrm{\acute{e}t}}(X)$. -/
@[expose]
def etaleTrivializableFrobeniusMap (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (r : ℕ) :
    etaleTrivializableSet X r → etaleTrivializableSet X r :=
  fun c ↦ ⟨frobeniusPullback X p hX r c.1, c.2.frobeniusPullback p hX⟩

/-- Coercion of `etaleTrivializableFrobeniusMap` to `VectorBundleClass X r`. -/
@[simp, grind =]
theorem coe_etaleTrivializableFrobeniusMap (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (c : etaleTrivializableSet X r) :
    (etaleTrivializableFrobeniusMap X p hX r c : VectorBundleClass X r) =
      frobeniusPullback X p hX r c.1 :=
  rfl

/-- Coercion of the `n`-th iterate of `etaleTrivializableFrobeniusMap` to `VectorBundleClass`. -/
@[simp, grind =]
theorem coe_iterate_etaleTrivializableFrobeniusMap (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ) (c : etaleTrivializableSet X r) :
    ((etaleTrivializableFrobeniusMap X p hX r)^[n] c : VectorBundleClass X r) =
      (frobeniusPullback X p hX r)^[n] c.1 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl

/-- When every class in $\mathrm{Vect}_r^{\mid n}(X, p)$ is étale-trivializable, the subtype
inclusion identifies the fixed-point set of $(\mathrm{Frob}_X^*)^{[n]}$ on
$\mathrm{Vect}_r^{\mathrm{\acute{e}t}}(X)$ bijectively with $\mathrm{Vect}_r^{\mid n}(X, p)$. -/
@[expose]
def etaleTrivializablePeriodDividingEquiv (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (r n : ℕ)
    (hEt : ∀ c ∈ periodDividingSet X p hX r n, c.IsEtaleTrivializable) :
    {c : etaleTrivializableSet X r //
      (etaleTrivializableFrobeniusMap X p hX r)^[n] c = c} ≃
      periodDividingSet X p hX r n where
  toFun x := ⟨x.1.1, by
    have hx := congrArg Subtype.val x.2
    rw [coe_iterate_etaleTrivializableFrobeniusMap] at hx
    exact hx⟩
  invFun y := ⟨⟨y.1, hEt y.1 y.2⟩, Subtype.ext <| by
    rw [coe_iterate_etaleTrivializableFrobeniusMap]
    exact y.2⟩
  left_inv x := by ext; rfl
  right_inv y := by ext; rfl

/-- Coercion of `etaleTrivializablePeriodDividingEquiv` to `VectorBundleClass X r`. -/
@[simp, grind =]
theorem coe_etaleTrivializablePeriodDividingEquiv (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ)
    (hEt : ∀ c ∈ periodDividingSet X p hX r n, c.IsEtaleTrivializable)
    (x : {c : etaleTrivializableSet X r //
      (etaleTrivializableFrobeniusMap X p hX r)^[n] c = c}) :
    ((etaleTrivializablePeriodDividingEquiv X p hX r n hEt x :
      periodDividingSet X p hX r n) : VectorBundleClass X r) = x.1.1 :=
  rfl

end EtaleFrobeniusRestriction

end VectorBundleClass


namespace projectiveLine

open TauCeti.AlgebraicGeometry.projectiveLine

section TwistingSheafClass

variable (k : Type u) [Field k]

/-- The rank-one vector bundle class $[\mathcal{O}_{\mathbb{P}^1_k}(d)] \in
\mathrm{Vect}_1(\mathbb{P}^1_k)$ of the twisting sheaf of degree $d \in \mathbb{Z}$. -/
def twistingSheafClass (d : ℤ) : VectorBundleClass (TauCeti.AlgebraicGeometry.projectiveLine k) 1 :=
  (VectorBundleClass.rankOneEquivPicard (TauCeti.AlgebraicGeometry.projectiveLine k)).symm
    (Additive.toMul ((picardDegreeEquiv k).symm d))

/-- The Picard degree of `twistingSheafClass k d` on $\mathbb{P}^1_k$ is `d`. -/
theorem picardDegreeEquiv_rankOneEquivPicard_twistingSheafClass (d : ℤ) :
    picardDegreeEquiv k
        (Additive.ofMul
          (VectorBundleClass.rankOneEquivPicard (TauCeti.AlgebraicGeometry.projectiveLine k)
            (twistingSheafClass k d))) = d := by
  rw [twistingSheafClass, Equiv.apply_symm_apply, ofMul_toMul, AddEquiv.apply_symm_apply]

/-- Two twisting-sheaf classes on $\mathbb{P}^1_k$ agree iff their degrees are equal. -/
@[simp, grind =]
theorem twistingSheafClass_eq_iff {d₁ d₂ : ℤ} :
    twistingSheafClass k d₁ = twistingSheafClass k d₂ ↔ d₁ = d₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hdeg := congrArg (fun c ↦ picardDegreeEquiv k
    (Additive.ofMul
      (VectorBundleClass.rankOneEquivPicard (TauCeti.AlgebraicGeometry.projectiveLine k) c))) h
  rwa [picardDegreeEquiv_rankOneEquivPicard_twistingSheafClass,
    picardDegreeEquiv_rankOneEquivPicard_twistingSheafClass] at hdeg

/-- The degree-`0` twisting-sheaf class on $\mathbb{P}^1_k$ is the trivial class `1`. -/
@[simp, grind =]
theorem twistingSheafClass_zero : twistingSheafClass k 0 = 1 := by
  rw [twistingSheafClass, map_zero, toMul_zero, VectorBundleClass.rankOneEquivPicard_symm_one]

end TwistingSheafClass

section CharP

variable (k : Type u) [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]

/-- Iterating absolute Frobenius pullback $n$ times on $\mathrm{Vect}_1(\mathbb{P}^1_k)$ sends
$[\mathcal{O}_{\mathbb{P}^1_k}(d)]$ to $[\mathcal{O}_{\mathbb{P}^1_k}(p^n d)]$. -/
theorem iterate_frobeniusPullback_twistingSheafClass
    (hP : (p : Γ(TauCeti.AlgebraicGeometry.projectiveLine k, ⊤)) = 0 :=
      Scheme.natCast_eq_zero_of_hom
        (TauCeti.AlgebraicGeometry.projectiveLine k ↘ Spec (.of k))
        (Scheme.natCast_spec_eq_zero (.of k))) (n : ℕ) (d : ℤ) :
    (VectorBundleClass.frobeniusPullback
        (TauCeti.AlgebraicGeometry.projectiveLine k) p hP 1)^[n]
        (twistingSheafClass k d) =
      twistingSheafClass k ((p : ℤ) ^ n * d) := by
  apply (VectorBundleClass.rankOneEquivPicard
    (TauCeti.AlgebraicGeometry.projectiveLine k)).injective
  apply Additive.ofMul.injective
  apply (picardDegreeEquiv k).injective
  rw [VectorBundleClass.rankOneEquivPicard_iterate_frobeniusPullback, ofMul_pow, map_nsmul,
    picardDegreeEquiv_rankOneEquivPicard_twistingSheafClass,
    picardDegreeEquiv_rankOneEquivPicard_twistingSheafClass, nsmul_eq_mul, Nat.cast_pow]

/-- On $\mathbb{P}^1_k$ in characteristic $p$, $[\mathcal{O}_{\mathbb{P}^1_k}(d)]$ is not
Frobenius-periodic at any $n > 0$ whenever $d \neq 0$. -/
theorem not_isFrobeniusPeriodicAt_twistingSheafClass
    (hP : (p : Γ(TauCeti.AlgebraicGeometry.projectiveLine k, ⊤)) = 0 :=
      Scheme.natCast_eq_zero_of_hom
        (TauCeti.AlgebraicGeometry.projectiveLine k ↘ Spec (.of k))
        (Scheme.natCast_spec_eq_zero (.of k)))
    {d : ℤ} (hd : d ≠ 0) {n : ℕ} (hn : 0 < n) :
    ¬ (twistingSheafClass k d).IsFrobeniusPeriodicAt p hP n := by
  rw [VectorBundleClass.IsFrobeniusPeriodicAt, Function.IsPeriodicPt, Function.IsFixedPt,
    iterate_frobeniusPullback_twistingSheafClass k p hP, twistingSheafClass_eq_iff]
  rintro ⟨-, hmul⟩
  have hgt : (1 : ℤ) < (p : ℤ) ^ n :=
    one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) hn.ne'
  have hsub : ((p : ℤ) ^ n - 1) * d = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  rcases mul_eq_zero.mp hsub with hp1 | hd0
  · linarith
  · exact hd hd0

/-- On $\mathbb{P}^1_k$ in characteristic $p$, $[\mathcal{O}_{\mathbb{P}^1_k}(d)]$ is not
Frobenius-periodic whenever $d \neq 0$. -/
theorem not_isFrobeniusPeriodic_twistingSheafClass
    (hP : (p : Γ(TauCeti.AlgebraicGeometry.projectiveLine k, ⊤)) = 0 :=
      Scheme.natCast_eq_zero_of_hom
        (TauCeti.AlgebraicGeometry.projectiveLine k ↘ Spec (.of k))
        (Scheme.natCast_spec_eq_zero (.of k)))
    {d : ℤ} (hd : d ≠ 0) :
    ¬ (twistingSheafClass k d).IsFrobeniusPeriodic p hP := by
  rintro ⟨n, hn⟩
  exact not_isFrobeniusPeriodicAt_twistingSheafClass k p hP hd hn.1 hn

/-- In particular, $[\mathcal{O}_{\mathbb{P}^1_k}(1)]$ is a non-trivial, non-Frobenius-periodic
rank-one vector bundle class on $\mathbb{P}^1_k$. -/
theorem not_isFrobeniusPeriodic_twistingSheafClass_one
    (hP : (p : Γ(TauCeti.AlgebraicGeometry.projectiveLine k, ⊤)) = 0 :=
      Scheme.natCast_eq_zero_of_hom
        (TauCeti.AlgebraicGeometry.projectiveLine k ↘ Spec (.of k))
        (Scheme.natCast_spec_eq_zero (.of k))) :
    ¬ (twistingSheafClass k 1).IsFrobeniusPeriodic p hP :=
  not_isFrobeniusPeriodic_twistingSheafClass k p hP one_ne_zero

/-- On $\mathbb{P}^1_k$, $[\mathcal{O}_{\mathbb{P}^1_k}(0)]$ is Frobenius-periodic at every
$n > 0$. -/
theorem isFrobeniusPeriodicAt_twistingSheafClass_zero
    (hP : (p : Γ(TauCeti.AlgebraicGeometry.projectiveLine k, ⊤)) = 0 :=
      Scheme.natCast_eq_zero_of_hom
        (TauCeti.AlgebraicGeometry.projectiveLine k ↘ Spec (.of k))
        (Scheme.natCast_spec_eq_zero (.of k)))
    {n : ℕ} (hn : 0 < n) :
    (twistingSheafClass k 0).IsFrobeniusPeriodicAt p hP n := by
  rw [VectorBundleClass.IsFrobeniusPeriodicAt, Function.IsPeriodicPt, Function.IsFixedPt,
    iterate_frobeniusPullback_twistingSheafClass k p hP, mul_zero]
  exact ⟨hn, rfl⟩

/-- On $\mathbb{P}^1_k$, $[\mathcal{O}_{\mathbb{P}^1_k}(0)]$ has minimal Frobenius period $1$. -/
theorem minimalFrobeniusPeriod_twistingSheafClass_zero
    (hP : (p : Γ(TauCeti.AlgebraicGeometry.projectiveLine k, ⊤)) = 0 :=
      Scheme.natCast_eq_zero_of_hom
        (TauCeti.AlgebraicGeometry.projectiveLine k ↘ Spec (.of k))
        (Scheme.natCast_spec_eq_zero (.of k))) :
    (twistingSheafClass k 0).minimalFrobeniusPeriod p hP = 1 := by
  rw [twistingSheafClass_zero, VectorBundleClass.minimalFrobeniusPeriod_eq_one_iff,
    VectorBundleClass.pullback_one]

end CharP

end projectiveLine

/-! ### 4. Iterated Frobenius action on free-bundle automorphism matrix coordinates -/

namespace FiniteLocallyFreeSheaf.FixedRank

open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (FixedRank)
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

section FrobeniusMatrixCoordinates

variable {X : Scheme.{u}}

/-- On any scheme $X$ in which the prime $p$ vanishes globally, pullback along the $n$-fold
absolute Frobenius $F_X^n : X \to X$ acts on $\mathrm{Aut}_{\mathcal{O}_X}(\mathcal{O}_X^{\oplus r})
\cong \mathrm{GL}_r(\Gamma(X, \top))$ by raising every matrix entry to its $p^n$-th power. -/
theorem freeAutMulEquivGL_pullbackFreeAutHom_iterateFrobenius_apply
    (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) (n r : ℕ) (e : Aut (free X r))
    (i j : Fin r) :
    (freeAutMulEquivGL X r (pullbackFreeAutHom (X.iterateFrobenius p hX n) r e) :
        Matrix (Fin r) (Fin r) Γ(X, ⊤)) i j =
      (freeAutMulEquivGL X r e : Matrix (Fin r) (Fin r) Γ(X, ⊤)) i j ^ (p ^ n) := by
  rw [freeAutMulEquivGL_pullbackFreeAutHom, Matrix.GeneralLinearGroup.map_apply]
  exact Scheme.iterateFrobenius_appTop_apply hX n _

/-- When $\Gamma(X, \top)$ has exponential characteristic $p$ (i.e., $X$ is nonempty of
characteristic $p$), pullback along $F_X^n$ acts on
$\mathrm{Aut}_{\mathcal{O}_X}(\mathcal{O}_X^{\oplus r}) \cong \mathrm{GL}_r(\Gamma(X, \top))$ as
`Matrix.GeneralLinearGroup.frobeniusEnd (Fin r) Γ(X, ⊤) p n`. -/
theorem freeAutMulEquivGL_pullbackFreeAutHom_iterateFrobenius
    (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) [ExpChar Γ(X, ⊤) p]
    (n r : ℕ) (e : Aut (free X r)) :
    freeAutMulEquivGL X r (pullbackFreeAutHom (X.iterateFrobenius p hX n) r e) =
      Matrix.GeneralLinearGroup.frobeniusEnd (Fin r) Γ(X, ⊤) p n (freeAutMulEquivGL X r e) := by
  ext i j
  rw [freeAutMulEquivGL_pullbackFreeAutHom_iterateFrobenius_apply,
    Matrix.GeneralLinearGroup.val_frobeniusEnd_apply]

end FrobeniusMatrixCoordinates

end FiniteLocallyFreeSheaf.FixedRank

end

end PaperLib.AlgebraicGeometry
