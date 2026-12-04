module

public import PaperLib.Algebra.KTheory.Determinant.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology
public import TauCeti.AlgebraicTopology.ClassifyingSpace.FirstHomology
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology

/-!
# Classifying Space $B\mathrm{GL}_n(R)$, Maximal Split Tori, and Weyl Equivariance

For a commutative ring $R$, this module develops Milnor's functorial classifying space of
$\mathrm{GL}_n(R)$, the maximal split diagonal torus $T_n(R) \hookrightarrow \mathrm{GL}_n(R)$,
Weyl permutation conjugation $S_n \hookrightarrow \mathrm{GL}_n(R)$, inner-conjugation triviality
and Weyl $S_n$-invariance on singular and group cohomology (and coinvariance on homology),
block-diagonal Whitney direct sums, rank-one stabilization, naturality of the classifying-space
cohomology and homology comparisons, and concrete arithmetic witnesses over $\mathbb{Z}[1/3]$ and
$\mathbb{Q}$.

## Main declarations

- `Iwasawa.SouleChern.Simplicial.diagonalTorusHom`, `mapTorusUnits`,
  `diagonalTorusClassifyingMap`, `glRingClassifyingMap`, `weylPermHom`, `torusWeylHom`,
  `weylPermHom_conj_diagonalTorusHom`: maximal split torus, Weyl permutations, and conjugation.
- `Iwasawa.SouleChern.Simplicial.groupCohomology_map_conj_eq_id`,
  `singularCohomologyMap_conj_classifyingSpaceMap_eq_id`, `weylInvariantGroupCohomology`,
  `weylInvariantSingularCohomology`: inner-conjugation triviality and Weyl $S_n$-invariance.
- `Iwasawa.SouleChern.Simplicial.blockDirectSumHom`, `stabilizeGLHom`,
  `glClassifyingCohomologyIso`, `glClassifyingHomologyIso`,
  `glClassifyingFirstHomologyEquiv`: block-diagonal Whitney sum, stabilization, and naturality.
- `Iwasawa.SouleChern.Simplicial.zInv3ToRat`, `zInv3ThreeUnit`,
  `torus_weyl_gl2_zInv3_witness`, `torus_weyl_gl3_rat_witness`: arithmetic witnesses.
-/

public section

namespace PaperLib.NumberTheory.Iwasawa.SouleChern.Simplicial

open CategoryTheory Matrix

/-! ### 1. Maximal Split Tori, Weyl Permutations, and Classifying-Space Conjugation -/

universe u

/-- Diagonal maximal split torus homomorphism $\iota_n : T_n(R) \to \mathrm{GL}_n(R)$
(`\label{def:sc_simp_torus_and_weyl}`). -/
@[expose]
def diagonalTorusHom (R : Type*) [CommRing R] (n : ℕ) : (Fin n → Rˣ) →* GL (Fin n) R :=
  TauCeti.diagGL

/-- Underlying diagonal matrix of `diagonalTorusHom R n u`
(`\label{prop:sc_simp_torus_weyl_identities}`). -/
@[simp] theorem coe_diagonalTorusHom (R : Type*) [CommRing R] (n : ℕ) (u : Fin n → Rˣ) :
    (diagonalTorusHom R n u : Matrix (Fin n) (Fin n) R) =
      Matrix.diagonal (fun i ↦ (u i : R)) :=
  TauCeti.diagGL_coe u

/-- Injectivity of `diagonalTorusHom R n` (`\label{prop:sc_simp_torus_weyl_identities}`). -/
theorem diagonalTorusHom_injective (R : Type*) [CommRing R] (n : ℕ) :
    Function.Injective (diagonalTorusHom R n) :=
  TauCeti.diagGL_injective

/-- Determinant formula $\det(\mathrm{diag}(u)) = \prod_i u_i$
(`\label{prop:sc_simp_torus_weyl_identities}`). -/
@[simp] theorem det_diagonalTorusHom (R : Type*) [CommRing R] (n : ℕ) (u : Fin n → Rˣ) :
    GeneralLinearGroup.det (diagonalTorusHom R n u) = ∏ i : Fin n, u i :=
  TauCeti.det_diagGL u

/-- Trace formula $\mathrm{tr}(\mathrm{diag}(u)) = \sum_i u_i$
(`\label{prop:sc_simp_torus_weyl_identities}`). -/
theorem trace_diagonalTorusHom (R : Type*) [CommRing R] (n : ℕ) (u : Fin n → Rˣ) :
    Matrix.trace (diagonalTorusHom R n u : Matrix (Fin n) (Fin n) R) = ∑ i : Fin n, (u i : R) :=
  TauCeti.trace_diagGL u

/-- Coordinatewise torus homomorphism $T_n(f) : T_n(R) \to T_n(S)$ induced by $f : R \to+* S$
(`\label{def:sc_simp_torus_and_weyl}`). -/
@[expose]
def mapTorusUnits {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (Fin n → Rˣ) →* (Fin n → Sˣ) :=
  MonoidHom.pi fun i ↦ (Units.map f.toMonoidHom).comp (Pi.evalMonoidHom (fun _ ↦ Rˣ) i)

/-- Coordinate evaluation of `mapTorusUnits`
(`\label{prop:sc_simp_torus_weyl_identities}`). -/
@[simp] theorem mapTorusUnits_apply {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (u : Fin n → Rˣ) (i : Fin n) :
    mapTorusUnits f n u i = Units.map f.toMonoidHom (u i) := rfl

/-- Ring-homomorphism naturality of `diagonalTorusHom`
(`\label{prop:sc_simp_torus_weyl_identities}`). -/
@[simp] theorem map_diagonalTorusHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (u : Fin n → Rˣ) :
    GeneralLinearGroup.map f (diagonalTorusHom R n u) =
      diagonalTorusHom S n (mapTorusUnits f n u) :=
  TauCeti.map_diagGL f u

/-- Homomorphism-level naturality $\mathrm{GL}_n(f) \circ \iota_n = \iota_n \circ T_n(f)$
(`\label{prop:sc_simp_torus_weyl_identities}`). -/
theorem map_comp_diagonalTorusHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (GeneralLinearGroup.map (n := Fin n) f).comp (diagonalTorusHom R n) =
      (diagonalTorusHom S n).comp (mapTorusUnits f n) := by
  ext u i j
  simp

/-- Classifying-space map $B\iota_n : B T_n(R) \to B\mathrm{GL}_n(R)$
(`\label{def:sc_simp_torus_and_weyl}`). -/
@[expose]
noncomputable def diagonalTorusClassifyingMap (R : Type u) [CommRing R] (n : ℕ) :
    C(TauCeti.classifyingSpace (Fin n → Rˣ), TauCeti.classifyingSpace (GL (Fin n) R)) :=
  (diagonalTorusHom R n).classifyingSpaceMap

/-- Classifying-space map $B\mathrm{GL}_n(f) : B\mathrm{GL}_n(R) \to B\mathrm{GL}_n(S)$
(`\label{def:sc_simp_torus_and_weyl}`). -/
@[expose]
noncomputable def glRingClassifyingMap {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (n : ℕ) :
    C(TauCeti.classifyingSpace (GL (Fin n) R), TauCeti.classifyingSpace (GL (Fin n) S)) :=
  (GeneralLinearGroup.map (n := Fin n) f).classifyingSpaceMap

/-- Strict identity law $B\mathrm{GL}_n(\mathrm{id}_R) = \mathrm{id}$
(`\label{prop:sc_simp_torus_weyl_identities}`). -/
@[simp] theorem glRingClassifyingMap_id (R : Type u) [CommRing R] (n : ℕ) :
    glRingClassifyingMap (RingHom.id R) n =
      ContinuousMap.id (TauCeti.classifyingSpace (GL (Fin n) R)) :=
  MonoidHom.classifyingSpaceMap_id

/-- Strict composition law $B\mathrm{GL}_n(g \circ f) = B\mathrm{GL}_n(g) \circ B\mathrm{GL}_n(f)$
(`\label{prop:sc_simp_torus_weyl_identities}`). -/
theorem glRingClassifyingMap_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (n : ℕ) :
    glRingClassifyingMap (g.comp f) n =
      (glRingClassifyingMap g n).comp (glRingClassifyingMap f n) := by
  have hmap : GeneralLinearGroup.map (n := Fin n) (g.comp f) =
      (GeneralLinearGroup.map (n := Fin n) g).comp (GeneralLinearGroup.map (n := Fin n) f) := by
    ext A i j
    simp
  change (GeneralLinearGroup.map (n := Fin n) (g.comp f)).classifyingSpaceMap =
    (GeneralLinearGroup.map (n := Fin n) g).classifyingSpaceMap.comp
      (GeneralLinearGroup.map (n := Fin n) f).classifyingSpaceMap
  rw [hmap, MonoidHom.classifyingSpaceMap_comp]

/-- Commutative square $B\mathrm{GL}_n(f) \circ B\iota_n = B\iota_n \circ B T_n(f)$
(`\label{prop:sc_simp_torus_weyl_identities}`). -/
theorem glRingClassifyingMap_comp_diagonalTorusClassifyingMap {R S : Type u}
    [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (glRingClassifyingMap f n).comp (diagonalTorusClassifyingMap R n) =
      (diagonalTorusClassifyingMap S n).comp (mapTorusUnits f n).classifyingSpaceMap := by
  change (GeneralLinearGroup.map (n := Fin n) f).classifyingSpaceMap.comp
      (diagonalTorusHom R n).classifyingSpaceMap =
    (diagonalTorusHom S n).classifyingSpaceMap.comp (mapTorusUnits f n).classifyingSpaceMap
  rw [← MonoidHom.classifyingSpaceMap_comp, ← MonoidHom.classifyingSpaceMap_comp]
  rw [map_comp_diagonalTorusHom]

/-- Weyl permutation matrix homomorphism $w_n : \mathrm{Perm}(\mathrm{Fin}\,n) \to
\mathrm{GL}_n(R)$ (`\label{def:sc_simp_torus_and_weyl}`). -/
@[expose]
def weylPermHom (R : Type*) [CommRing R] (n : ℕ) : Equiv.Perm (Fin n) →* GL (Fin n) R :=
  TauCeti.permutationGL

/-- Underlying permutation matrix of `weylPermHom R n w`
(`\label{prop:sc_simp_torus_weyl_identities}`). -/
@[simp] theorem coe_weylPermHom (R : Type*) [CommRing R] (n : ℕ) (w : Equiv.Perm (Fin n)) :
    (weylPermHom R n w : Matrix (Fin n) (Fin n) R) = w⁻¹.permMatrix R :=
  TauCeti.permutationGL_coe w

/-- Injectivity of `weylPermHom R n` when `[Nontrivial R]`
(`\label{prop:sc_simp_torus_weyl_identities}`). -/
theorem weylPermHom_injective (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    Function.Injective (weylPermHom R n) := by
  intro w₁ w₂ hw
  apply Equiv.ext
  intro i
  by_contra hne
  have hentry := congrArg (fun g : GL (Fin n) R ↦ (g : Matrix (Fin n) (Fin n) R) (w₁ i) i) hw
  rw [coe_weylPermHom, coe_weylPermHom] at hentry
  have hleft : (w₁⁻¹.permMatrix R) (w₁ i) i = 1 := by simp [Equiv.Perm.permMatrix]
  have hright : (w₂⁻¹.permMatrix R) (w₁ i) i = 0 := by
    simp [Equiv.Perm.permMatrix, Equiv.symm_apply_eq, hne]
  rw [hleft, hright] at hentry
  exact one_ne_zero hentry

/-- Determinant of `weylPermHom R n w` equals the sign of $w$
(`\label{prop:sc_simp_torus_weyl_identities}`). -/
theorem det_weylPermHom (R : Type*) [CommRing R] (n : ℕ) (w : Equiv.Perm (Fin n)) :
    (GeneralLinearGroup.det (weylPermHom R n w) : R) = ((Equiv.Perm.sign w : ℤ) : R) := by
  rw [GeneralLinearGroup.val_det_apply, coe_weylPermHom, Matrix.det_permutation]
  rw [Equiv.Perm.sign_inv]

/-- Ring-homomorphism naturality of `weylPermHom`
(`\label{prop:sc_simp_torus_weyl_identities}`). -/
@[simp] theorem map_weylPermHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (w : Equiv.Perm (Fin n)) :
    GeneralLinearGroup.map f (weylPermHom R n w) = weylPermHom S n w :=
  TauCeti.map_permutationGL f w

/-- Coordinate relabeling Weyl homomorphism $\tau_n(w)(u) = u \circ w^{-1}$ on $T_n(R)$
(`\label{def:sc_simp_torus_and_weyl}`). -/
@[expose]
def torusWeylHom (R : Type*) [CommRing R] (n : ℕ) (w : Equiv.Perm (Fin n)) :
    (Fin n → Rˣ) →* (Fin n → Rˣ) where
  toFun u := u ∘ ⇑w.symm
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `torusWeylHom R n w` on $u$
(`\label{prop:sc_simp_torus_weyl_identities}`). -/
@[simp] theorem torusWeylHom_apply (R : Type*) [CommRing R] (n : ℕ) (w : Equiv.Perm (Fin n))
    (u : Fin n → Rˣ) :
    torusWeylHom R n w u = u ∘ ⇑w.symm := rfl

/-- **Exact Weyl conjugation identity**: $w_n(w)\,\iota_n(u)\,w_n(w)^{-1} = \iota_n(u \circ w^{-1})$
(`\label{prop:sc_simp_torus_weyl_identities}`). -/
@[simp] theorem weylPermHom_conj_diagonalTorusHom (R : Type*) [CommRing R] (n : ℕ)
    (w : Equiv.Perm (Fin n)) (u : Fin n → Rˣ) :
    weylPermHom R n w * diagonalTorusHom R n u * (weylPermHom R n w)⁻¹ =
      diagonalTorusHom R n (u ∘ ⇑w.symm) :=
  TauCeti.permutationGL_mul_diagGL_mul_inv w u

/-- Homomorphism form $\mathrm{conj}(w_n(w)) \circ \iota_n = \iota_n \circ \tau_n(w)$
(`\label{prop:sc_simp_torus_weyl_identities}`). -/
theorem mulAutConj_weylPermHom_comp_diagonalTorusHom (R : Type*) [CommRing R] (n : ℕ)
    (w : Equiv.Perm (Fin n)) :
    (MulAut.conj (weylPermHom R n w)).toMonoidHom.comp (diagonalTorusHom R n) =
      (diagonalTorusHom R n).comp (torusWeylHom R n w) := by
  ext u : 1
  exact weylPermHom_conj_diagonalTorusHom R n w u

/-! #### Inner-Conjugation Triviality and Weyl $S_n$-Equivariance -/

/-- **Inner-conjugation triviality in group cohomology**: `MulAut.conj g` acts as the identity on
$H^d(G, M)$ (`\label{thm:sc_simp_conj_and_weyl_invariance}`). -/
theorem groupCohomology_map_conj_eq_id {k G M : Type u} [CommRing k] [Group G]
    [AddCommGroup M] [Module k M] (g : G) (d : ℕ) :
    groupCohomology.map (MulAut.conj g).toMonoidHom
      (A := Rep.trivial k G M) (B := Rep.trivial k G M) (𝟙 (Rep.trivial k G M)) d =
      𝟙 (groupCohomology (Rep.trivial k G M) d) := by
  let E : TopCat.{u} := TopCat.of (TauCeti.universalGSpace G)
  let B : TopCat.{u} := TopCat.of (TauCeti.classifyingSpace G)
  let p : E ⟶ B :=
    TopCat.ofHom ⟨TauCeti.classifyingSpaceProj G, TauCeti.continuous_classifyingSpaceProj G⟩
  let lg : E ⟶ E := TopCat.ofHom ⟨fun x ↦ g • x, continuous_const_smul g⟩
  have hlg : ∀ (h : G) (x : E), lg (h • x) = (MulAut.conj g).toMonoidHom h • lg x := by
    intro h x
    change g • (h • x) = (g * h * g⁻¹) • (g • x)
    rw [smul_smul, smul_smul]
    congr 1
    group
  have hcov : p ≫ 𝟙 B = lg ≫ p :=
    ConcreteCategory.hom_ext _ _ fun x ↦ (TauCeti.classifyingSpaceProj_smul g x).symm
  have hnat :=
    IsQuotientCoveringMap.singularCohomologyMap_comp_singularCohomologyIsoGroupCohomology_hom
      (E := E) (p := p) (TauCeti.isQuotientCoveringMap_classifyingSpaceProj G) k M
      (F := E) (q := p) (TauCeti.isQuotientCoveringMap_classifyingSpaceProj G)
      (φ := (MulAut.conj g).toMonoidHom) lg hlg (𝟙 B) hcov d
  rw [TopCat.singularCohomologyMap_id, Category.id_comp] at hnat
  exact (cancel_epi (IsQuotientCoveringMap.singularCohomologyIsoGroupCohomology
    (E := E) (p := p) (TauCeti.isQuotientCoveringMap_classifyingSpaceProj G) k M d).hom).mp
    (hnat.symm.trans (Category.comp_id _).symm)

/-- **Inner-conjugation triviality on singular cohomology of $BG$**
(`\label{thm:sc_simp_conj_and_weyl_invariance}`). -/
theorem singularCohomologyMap_conj_classifyingSpaceMap_eq_id {k G M : Type u} [CommRing k]
    [Group G] [AddCommGroup M] [Module k M] (g : G) (d : ℕ) :
    TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k M)
      (TopCat.ofHom ((MulAut.conj g).toMonoidHom).classifyingSpaceMap) d = 𝟙 _ := by
  let cg := (MulAut.conj g).toMonoidHom
  have hnat := cg.classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality k M d
  rw [groupCohomology_map_conj_eq_id g d, Category.comp_id] at hnat
  exact (cancel_mono (TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology k G M d).hom).mp
    (hnat.trans (Category.id_comp _).symm)

/-- **Inner-conjugation triviality in group homology**: `MulAut.conj g` acts as the identity on
$H_d(G, k)$ (`\label{thm:sc_simp_conj_and_weyl_invariance}`). -/
theorem groupHomology_map_conj_eq_id {k G : Type u} [CommRing k] [Group G]
    (g : G) (d : ℕ) :
    groupHomology.map (MulAut.conj g).toMonoidHom
      (A := Rep.trivial k G k) (B := Rep.trivial k G k) (𝟙 (Rep.trivial k G k)) d =
      𝟙 (groupHomology (Rep.trivial k G k) d) := by
  let E : TopCat.{u} := TopCat.of (TauCeti.universalGSpace G)
  let B : TopCat.{u} := TopCat.of (TauCeti.classifyingSpace G)
  let p : E ⟶ B :=
    TopCat.ofHom ⟨TauCeti.classifyingSpaceProj G, TauCeti.continuous_classifyingSpaceProj G⟩
  let lg : E ⟶ E := TopCat.ofHom ⟨fun x ↦ g • x, continuous_const_smul g⟩
  have hlg : ∀ (h : G) (x : E), lg (h • x) = (MulAut.conj g).toMonoidHom h • lg x := by
    intro h x
    change g • (h • x) = (g * h * g⁻¹) • (g • x)
    rw [smul_smul, smul_smul]
    congr 1
    group
  have hcov : p ≫ 𝟙 B = lg ≫ p :=
    ConcreteCategory.hom_ext _ _ fun x ↦ (TauCeti.classifyingSpaceProj_smul g x).symm
  have hnat :=
    IsQuotientCoveringMap.singularHomologyIsoGroupHomology_hom_naturality
      (E := E) (p := p) (TauCeti.isQuotientCoveringMap_classifyingSpaceProj G) k
      (F := E) (q := p) (TauCeti.isQuotientCoveringMap_classifyingSpaceProj G)
      (φ := (MulAut.conj g).toMonoidHom) lg hlg (𝟙 B) hcov d
  rw [(TauCeti.singularChains k).map_id, HomologicalComplex.homologyMap_id] at hnat
  rw [Category.id_comp] at hnat
  exact (cancel_epi (IsQuotientCoveringMap.singularHomologyIsoGroupHomology
    (E := E) (p := p) (TauCeti.isQuotientCoveringMap_classifyingSpaceProj G) k d).hom).mp
    (hnat.symm.trans (Category.comp_id _).symm)

/-- **Inner-conjugation triviality on singular homology of $BG$**
(`\label{thm:sc_simp_conj_and_weyl_invariance}`). -/
theorem singularHomologyMap_conj_classifyingSpaceMap_eq_id {k G : Type u} [CommRing k]
    [Group G] (g : G) (d : ℕ) :
    HomologicalComplex.homologyMap
      ((TauCeti.singularChains k).map
        (TopCat.ofHom ((MulAut.conj g).toMonoidHom).classifyingSpaceMap)) d = 𝟙 _ := by
  let cg := (MulAut.conj g).toMonoidHom
  have hnat := cg.classifyingSpaceSingularHomologyIsoGroupHomology_hom_naturality k d
  rw [groupHomology_map_conj_eq_id g d, Category.comp_id] at hnat
  exact (cancel_mono (TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology k G d).hom).mp
    (hnat.trans (Category.id_comp _).symm)

/-- **Weyl $S_n$-invariance of singular cohomology restriction** from $B\mathrm{GL}_n(R)$ to
$BT_n(R)$ (`\label{thm:sc_simp_conj_and_weyl_invariance}`). -/
theorem singularCohomology_diagonalTorusClassifyingMap_weyl_invariant (k R M : Type u)
    [CommRing k] [CommRing R] [AddCommGroup M] [Module k M] (n d : ℕ) (w : Equiv.Perm (Fin n)) :
    TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k M)
        (TopCat.ofHom (diagonalTorusClassifyingMap R n)) d ≫
      TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k M)
        (TopCat.ofHom (torusWeylHom R n w).classifyingSpaceMap) d =
    TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k M)
      (TopCat.ofHom (diagonalTorusClassifyingMap R n)) d := by
  have hmap :
      TopCat.ofHom (torusWeylHom R n w).classifyingSpaceMap ≫
        TopCat.ofHom (diagonalTorusClassifyingMap R n) =
      TopCat.ofHom (diagonalTorusClassifyingMap R n) ≫
        TopCat.ofHom ((MulAut.conj (weylPermHom R n w)).toMonoidHom).classifyingSpaceMap := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    change ((diagonalTorusHom R n).classifyingSpaceMap.comp
        (torusWeylHom R n w).classifyingSpaceMap) x =
      (((MulAut.conj (weylPermHom R n w)).toMonoidHom).classifyingSpaceMap.comp
        (diagonalTorusHom R n).classifyingSpaceMap) x
    rw [← MonoidHom.classifyingSpaceMap_comp, ← MonoidHom.classifyingSpaceMap_comp]
    rw [mulAutConj_weylPermHom_comp_diagonalTorusHom]
  have hfunL := TopCat.singularCohomologyMap_comp (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k M) (TopCat.ofHom (torusWeylHom R n w).classifyingSpaceMap)
    (TopCat.ofHom (diagonalTorusClassifyingMap R n)) d
  have hfunR := TopCat.singularCohomologyMap_comp (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k M) (TopCat.ofHom (diagonalTorusClassifyingMap R n))
    (TopCat.ofHom ((MulAut.conj (weylPermHom R n w)).toMonoidHom).classifyingSpaceMap) d
  rw [← hfunL, hmap, hfunR, singularCohomologyMap_conj_classifyingSpaceMap_eq_id]
  exact Category.id_comp _

/-- **Weyl $S_n$-invariance of group cohomology restriction** from $\mathrm{GL}_n(R)$ to $T_n(R)$
(`\label{thm:sc_simp_conj_and_weyl_invariance}`). -/
theorem groupCohomology_diagonalTorusHom_weyl_invariant (k R M : Type u) [CommRing k]
    [CommRing R] [AddCommGroup M] [Module k M] (n d : ℕ) (w : Equiv.Perm (Fin n)) :
    groupCohomology.map (diagonalTorusHom R n)
        (A := Rep.trivial k (GL (Fin n) R) M)
        (B := Rep.trivial k (Fin n → Rˣ) M) (𝟙 (Rep.trivial k (Fin n → Rˣ) M)) d ≫
      groupCohomology.map (torusWeylHom R n w)
        (A := Rep.trivial k (Fin n → Rˣ) M)
        (B := Rep.trivial k (Fin n → Rˣ) M) (𝟙 (Rep.trivial k (Fin n → Rˣ) M)) d =
    groupCohomology.map (diagonalTorusHom R n)
      (A := Rep.trivial k (GL (Fin n) R) M)
      (B := Rep.trivial k (Fin n → Rˣ) M) (𝟙 (Rep.trivial k (Fin n → Rˣ) M)) d := by
  let A_GL := Rep.trivial k (GL (Fin n) R) M
  let A_T := Rep.trivial k (Fin n → Rˣ) M
  have hc1 := groupCohomology.map_comp (diagonalTorusHom R n) (torusWeylHom R n w)
    (A := A_GL) (B := A_T) (C := A_T) (𝟙 A_T) (𝟙 A_T) d
  have hc2 := groupCohomology.map_comp (MulAut.conj (weylPermHom R n w)).toMonoidHom
    (diagonalTorusHom R n) (A := A_GL) (B := A_GL) (C := A_T) (𝟙 A_GL) (𝟙 A_T) d
  have hcg := groupCohomology.map_congr (A := A_GL) (B := A_T)
    (f := (diagonalTorusHom R n).comp (torusWeylHom R n w))
    (g := (MulAut.conj (weylPermHom R n w)).toMonoidHom.comp (diagonalTorusHom R n))
    (φ := (Rep.resFunctor (torusWeylHom R n w)).map (𝟙 A_T) ≫ 𝟙 A_T)
    (ψ := (Rep.resFunctor (diagonalTorusHom R n)).map (𝟙 A_GL) ≫ 𝟙 A_T)
    (mulAutConj_weylPermHom_comp_diagonalTorusHom R n w).symm rfl d
  exact hc1.symm.trans (hcg.trans (hc2.trans
    ((congrArg (· ≫ _) (groupCohomology_map_conj_eq_id (weylPermHom R n w) d)).trans
      (Category.id_comp _))))

/-- **Weyl $S_n$-coinvariance of singular homology pushforward** from $BT_n(R)$ to
$B\mathrm{GL}_n(R)$ (`\label{thm:sc_simp_conj_and_weyl_invariance}`). -/
theorem singularHomology_diagonalTorusClassifyingMap_weyl_coinvariant (k R : Type u) [CommRing k]
    [CommRing R] (n d : ℕ) (w : Equiv.Perm (Fin n)) :
    HomologicalComplex.homologyMap
        ((TauCeti.singularChains k).map (TopCat.ofHom (torusWeylHom R n w).classifyingSpaceMap)) d ≫
      HomologicalComplex.homologyMap
        ((TauCeti.singularChains k).map (TopCat.ofHom (diagonalTorusClassifyingMap R n))) d =
    HomologicalComplex.homologyMap
      ((TauCeti.singularChains k).map (TopCat.ofHom (diagonalTorusClassifyingMap R n))) d := by
  have hmap :
      TopCat.ofHom (torusWeylHom R n w).classifyingSpaceMap ≫
        TopCat.ofHom (diagonalTorusClassifyingMap R n) =
      TopCat.ofHom (diagonalTorusClassifyingMap R n) ≫
        TopCat.ofHom ((MulAut.conj (weylPermHom R n w)).toMonoidHom).classifyingSpaceMap := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    change ((diagonalTorusHom R n).classifyingSpaceMap.comp
        (torusWeylHom R n w).classifyingSpaceMap) x =
      (((MulAut.conj (weylPermHom R n w)).toMonoidHom).classifyingSpaceMap.comp
        (diagonalTorusHom R n).classifyingSpaceMap) x
    rw [← MonoidHom.classifyingSpaceMap_comp, ← MonoidHom.classifyingSpaceMap_comp]
    rw [mulAutConj_weylPermHom_comp_diagonalTorusHom]
  rw [← HomologicalComplex.homologyMap_comp, ← (TauCeti.singularChains k).map_comp, hmap]
  rw [(TauCeti.singularChains k).map_comp, HomologicalComplex.homologyMap_comp]
  rw [singularHomologyMap_conj_classifyingSpaceMap_eq_id, Category.comp_id]

/-- **Weyl $S_n$-coinvariance of group homology pushforward** from $T_n(R)$ to $\mathrm{GL}_n(R)$
(`\label{thm:sc_simp_conj_and_weyl_invariance}`). -/
theorem groupHomology_diagonalTorusHom_weyl_coinvariant (k R : Type u) [CommRing k]
    [CommRing R] (n d : ℕ) (w : Equiv.Perm (Fin n)) :
    groupHomology.map (torusWeylHom R n w)
        (A := Rep.trivial k (Fin n → Rˣ) k)
        (B := Rep.trivial k (Fin n → Rˣ) k) (𝟙 (Rep.trivial k (Fin n → Rˣ) k)) d ≫
      groupHomology.map (diagonalTorusHom R n)
        (A := Rep.trivial k (Fin n → Rˣ) k)
        (B := Rep.trivial k (GL (Fin n) R) k) (𝟙 (Rep.trivial k (Fin n → Rˣ) k)) d =
    groupHomology.map (diagonalTorusHom R n)
      (A := Rep.trivial k (Fin n → Rˣ) k)
      (B := Rep.trivial k (GL (Fin n) R) k) (𝟙 (Rep.trivial k (Fin n → Rˣ) k)) d := by
  let A_T := Rep.trivial k (Fin n → Rˣ) k
  let A_GL := Rep.trivial k (GL (Fin n) R) k
  have hc1 := groupHomology.map_comp (torusWeylHom R n w) (diagonalTorusHom R n)
    (A := A_T) (B := A_T) (C := A_GL) (𝟙 A_T) (𝟙 A_T) d
  have hc2 := groupHomology.map_comp (diagonalTorusHom R n)
    (MulAut.conj (weylPermHom R n w)).toMonoidHom
    (A := A_T) (B := A_GL) (C := A_GL) (𝟙 A_T) (𝟙 A_GL) d
  have hcg := groupHomology.map_congr (A := A_T) (B := A_GL)
    (f := (diagonalTorusHom R n).comp (torusWeylHom R n w))
    (g := (MulAut.conj (weylPermHom R n w)).toMonoidHom.comp (diagonalTorusHom R n))
    (φ := 𝟙 A_T ≫ (Rep.resFunctor (torusWeylHom R n w)).map (𝟙 A_T))
    (ψ := 𝟙 A_T ≫ (Rep.resFunctor (diagonalTorusHom R n)).map (𝟙 A_GL))
    (mulAutConj_weylPermHom_comp_diagonalTorusHom R n w).symm rfl d
  exact hc1.symm.trans (hcg.trans (hc2.trans
    ((congrArg (_ ≫ ·) (groupHomology_map_conj_eq_id (weylPermHom R n w) d)).trans
      (Category.comp_id _))))

/-- Submodule $H^d(T_n(R), M)^{S_n}$ of Weyl $S_n$-invariant group cohomology classes
(`\label{def:sc_simp_torus_and_weyl}`). -/
@[expose]
noncomputable def weylInvariantGroupCohomology (k R M : Type u) [CommRing k] [CommRing R]
    [AddCommGroup M] [Module k M] (n d : ℕ) :
    Submodule k (groupCohomology (Rep.trivial k (Fin n → Rˣ) M) d) where
  carrier := {x | ∀ w : Equiv.Perm (Fin n),
    (groupCohomology.map (torusWeylHom R n w)
      (A := Rep.trivial k (Fin n → Rˣ) M) (B := Rep.trivial k (Fin n → Rˣ) M)
      (𝟙 (Rep.trivial k (Fin n → Rˣ) M)) d).hom x = x}
  zero_mem' _ := map_zero _
  add_mem' {x y} hx hy w :=
    ((groupCohomology.map (torusWeylHom R n w)
      (A := Rep.trivial k (Fin n → Rˣ) M) (B := Rep.trivial k (Fin n → Rˣ) M)
      (𝟙 (Rep.trivial k (Fin n → Rˣ) M)) d).hom.map_add x y).trans (congrArg₂ (· + ·) (hx w) (hy w))
  smul_mem' c {x} hx w :=
    ((groupCohomology.map (torusWeylHom R n w)
      (A := Rep.trivial k (Fin n → Rˣ) M) (B := Rep.trivial k (Fin n → Rˣ) M)
      (𝟙 (Rep.trivial k (Fin n → Rˣ) M)) d).hom.map_smul c x).trans (congrArg (c • ·) (hx w))

/-- Membership characterization for `weylInvariantGroupCohomology`
(`\label{thm:sc_simp_conj_and_weyl_invariance}`). -/
theorem mem_weylInvariantGroupCohomology_iff {k R M : Type u} [CommRing k] [CommRing R]
    [AddCommGroup M] [Module k M] {n d : ℕ}
    {x : groupCohomology (Rep.trivial k (Fin n → Rˣ) M) d} :
    x ∈ weylInvariantGroupCohomology k R M n d ↔
      ∀ w : Equiv.Perm (Fin n),
        (groupCohomology.map (torusWeylHom R n w)
          (A := Rep.trivial k (Fin n → Rˣ) M) (B := Rep.trivial k (Fin n → Rˣ) M)
          (𝟙 (Rep.trivial k (Fin n → Rˣ) M)) d).hom x = x :=
  Iff.rfl

/-- Restriction from $\mathrm{GL}_n(R)$ lands in `weylInvariantGroupCohomology`
(`\label{thm:sc_simp_conj_and_weyl_invariance}`). -/
theorem mem_weylInvariantGroupCohomology_of_res (k R M : Type u) [CommRing k] [CommRing R]
    [AddCommGroup M] [Module k M] (n d : ℕ)
    (c : groupCohomology (Rep.trivial k (GL (Fin n) R) M) d) :
    (groupCohomology.map (diagonalTorusHom R n)
      (A := Rep.trivial k (GL (Fin n) R) M) (B := Rep.trivial k (Fin n → Rˣ) M)
      (𝟙 (Rep.trivial k (Fin n → Rˣ) M)) d).hom c ∈
      weylInvariantGroupCohomology k R M n d :=
  fun w ↦ ConcreteCategory.congr_hom
    (groupCohomology_diagonalTorusHom_weyl_invariant k R M n d w) c

/-- Submodule of Weyl $S_n$-invariant singular cohomology classes of $BT_n(R)$
(`\label{def:sc_simp_torus_and_weyl}`). -/
@[expose]
noncomputable def weylInvariantSingularCohomology (k R M : Type u) [CommRing k] [CommRing R]
    [AddCommGroup M] [Module k M] (n d : ℕ) :
    Submodule k
      ((TopCat.of (TauCeti.classifyingSpace (Fin n → Rˣ))).singularCohomology
        (ModuleCat.of k k) k (ModuleCat.of k M) d) where
  carrier := {x | ∀ w : Equiv.Perm (Fin n),
    (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k M)
      (TopCat.ofHom (torusWeylHom R n w).classifyingSpaceMap) d).hom x = x}
  zero_mem' _ := map_zero _
  add_mem' {x y} hx hy w :=
    ((TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k M)
      (TopCat.ofHom (torusWeylHom R n w).classifyingSpaceMap) d).hom.map_add x y).trans
      (congrArg₂ (· + ·) (hx w) (hy w))
  smul_mem' c {x} hx w :=
    ((TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k M)
      (TopCat.ofHom (torusWeylHom R n w).classifyingSpaceMap) d).hom.map_smul c x).trans
      (congrArg (c • ·) (hx w))

/-- Membership characterization for `weylInvariantSingularCohomology`
(`\label{thm:sc_simp_conj_and_weyl_invariance}`). -/
theorem mem_weylInvariantSingularCohomology_iff {k R M : Type u} [CommRing k] [CommRing R]
    [AddCommGroup M] [Module k M] {n d : ℕ}
    {x : (TopCat.of (TauCeti.classifyingSpace (Fin n → Rˣ))).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) d} :
    x ∈ weylInvariantSingularCohomology k R M n d ↔
      ∀ w : Equiv.Perm (Fin n),
        (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k M)
          (TopCat.ofHom (torusWeylHom R n w).classifyingSpaceMap) d).hom x = x :=
  Iff.rfl

/-- Restriction from $B\mathrm{GL}_n(R)$ lands in `weylInvariantSingularCohomology`
(`\label{thm:sc_simp_conj_and_weyl_invariance}`). -/
theorem mem_weylInvariantSingularCohomology_of_res (k R M : Type u) [CommRing k] [CommRing R]
    [AddCommGroup M] [Module k M] (n d : ℕ)
    (c : (TopCat.of (TauCeti.classifyingSpace (GL (Fin n) R))).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) d) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k M)
      (TopCat.ofHom (diagonalTorusClassifyingMap R n)) d).hom c ∈
      weylInvariantSingularCohomology k R M n d :=
  fun w ↦ ConcreteCategory.congr_hom
    (singularCohomology_diagonalTorusClassifyingMap_weyl_invariant k R M n d w) c

/-! ### 2. Block-Diagonal Direct Sum, Stabilization, and Cohomological Comparison -/

/-- Block-diagonal direct sum homomorphism $\oplus_{n,m} : \mathrm{GL}_n(R) \times
\mathrm{GL}_m(R) \to \mathrm{GL}_{n+m}(R)$ (`\label{def:sc_simp_block_and_stabilize}`). -/
@[expose]
def blockDirectSumHom (R : Type*) [CommRing R] (n m : ℕ) :
    GL (Fin n) R × GL (Fin m) R →* GL (Fin (n + m)) R :=
  (finSumFinEquiv.reindexGL R).toMonoidHom.comp TauCeti.fromBlocksGL

/-- Classifying-space Whitney direct sum map $B\oplus_{n,m}$
(`\label{def:sc_simp_block_and_stabilize}`). -/
@[expose]
noncomputable def blockDirectSumClassifyingMap (R : Type u) [CommRing R] (n m : ℕ) :
    C(TauCeti.classifyingSpace (GL (Fin n) R × GL (Fin m) R),
      TauCeti.classifyingSpace (GL (Fin (n + m)) R)) :=
  (blockDirectSumHom R n m).classifyingSpaceMap

/-- Injectivity of `blockDirectSumHom R n m`
(`\label{prop:sc_simp_block_stabilize_properties}`). -/
theorem blockDirectSumHom_injective (R : Type*) [CommRing R] (n m : ℕ) :
    Function.Injective (blockDirectSumHom R n m) := by
  rintro ⟨A₁, B₁⟩ ⟨A₂, B₂⟩ h
  have hfb := (finSumFinEquiv.reindexGL R).injective h
  have hmat := congrArg (fun g : GL (Fin n ⊕ Fin m) R ↦
    (g : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) R)) hfb
  rw [TauCeti.coe_fromBlocksGL, TauCeti.coe_fromBlocksGL] at hmat
  refine Prod.ext (Units.ext (Matrix.ext fun i j ↦ ?_)) (Units.ext (Matrix.ext fun i j ↦ ?_))
  · exact congrFun (congrFun hmat (Sum.inl i)) (Sum.inl j)
  · exact congrFun (congrFun hmat (Sum.inr i)) (Sum.inr j)

/-- Multiplicativity $\det(A \oplus B) = \det A \cdot \det B$ on `blockDirectSumHom`
(`\label{prop:sc_simp_block_stabilize_properties}`). -/
@[simp] theorem det_blockDirectSumHom (R : Type*) [CommRing R] (n m : ℕ)
    (A : GL (Fin n) R) (B : GL (Fin m) R) :
    GeneralLinearGroup.det (blockDirectSumHom R n m (A, B)) =
      GeneralLinearGroup.det A * GeneralLinearGroup.det B := by
  ext
  change (GeneralLinearGroup.det ((finSumFinEquiv.reindexGL R)
      (TauCeti.fromBlocksGL (A, B))) : R) =
    (GeneralLinearGroup.det A : R) * (GeneralLinearGroup.det B : R)
  simp [GeneralLinearGroup.val_det_apply, Equiv.coe_reindexGL, TauCeti.coe_fromBlocksGL,
    Matrix.det_submatrix_equiv_self]

/-- Ring-homomorphism naturality of `blockDirectSumHom`
(`\label{prop:sc_simp_block_stabilize_properties}`). -/
theorem map_blockDirectSumHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n m : ℕ)
    (A : GL (Fin n) R) (B : GL (Fin m) R) :
    GeneralLinearGroup.map f (blockDirectSumHom R n m (A, B)) =
      blockDirectSumHom S n m (GeneralLinearGroup.map f A, GeneralLinearGroup.map f B) := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  change f (((finSumFinEquiv.reindexGL R) (TauCeti.fromBlocksGL (A, B)) :
      Matrix _ _ R) (finSumFinEquiv i) (finSumFinEquiv j)) =
    (((finSumFinEquiv.reindexGL S)
      (TauCeti.fromBlocksGL (GeneralLinearGroup.map f A, GeneralLinearGroup.map f B)) :
        Matrix _ _ S) (finSumFinEquiv i) (finSumFinEquiv j))
  rcases i with i | i
  · rcases j with j | j
    · simp [Equiv.coe_reindexGL]
    · simp [Equiv.coe_reindexGL]
  · rcases j with j | j
    · simp [Equiv.coe_reindexGL]
    · simp [Equiv.coe_reindexGL]

/-- Compatibility of `blockDirectSumHom` with `diagonalTorusHom`
(`\label{prop:sc_simp_block_stabilize_properties}`). -/
@[simp] theorem blockDirectSumHom_diagonalTorusHom (R : Type*) [CommRing R] (n m : ℕ)
    (u : Fin n → Rˣ) (v : Fin m → Rˣ) :
    blockDirectSumHom R n m (diagonalTorusHom R n u, diagonalTorusHom R m v) =
      diagonalTorusHom R (n + m) (Sum.elim u v ∘ finSumFinEquiv.symm) := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  change (((finSumFinEquiv.reindexGL R)
      (TauCeti.fromBlocksGL (diagonalTorusHom R n u, diagonalTorusHom R m v)) :
        Matrix _ _ R) (finSumFinEquiv i) (finSumFinEquiv j)) =
    (diagonalTorusHom R (n + m) (Sum.elim u v ∘ finSumFinEquiv.symm) :
      Matrix _ _ R) (finSumFinEquiv i) (finSumFinEquiv j)
  simp only [Equiv.coe_reindexGL, submatrix_apply, finSumFinEquiv.symm_apply_apply,
    TauCeti.coe_fromBlocksGL, coe_diagonalTorusHom, Matrix.diagonal_apply,
    finSumFinEquiv.apply_eq_iff_eq, Function.comp_apply]
  rcases i with i | i
  · rcases j with j | j
    · simp [Matrix.diagonal_apply]
    · simp
  · rcases j with j | j
    · simp
    · simp [Matrix.diagonal_apply]

/-- Rank-one stabilization homomorphism $\mathrm{stab}_n : \mathrm{GL}_n(R) \to
\mathrm{GL}_{n+1}(R)$ (`\label{def:sc_simp_block_and_stabilize}`). -/
@[expose]
def stabilizeGLHom (R : Type*) [CommRing R] (n : ℕ) : GL (Fin n) R →* GL (Fin (n + 1)) R :=
  (blockDirectSumHom R n 1).comp (MonoidHom.inl (GL (Fin n) R) (GL (Fin 1) R))

/-- Classifying-space stabilization map $B\,\mathrm{stab}_n$
(`\label{def:sc_simp_block_and_stabilize}`). -/
@[expose]
noncomputable def stabilizeGLClassifyingMap (R : Type u) [CommRing R] (n : ℕ) :
    C(TauCeti.classifyingSpace (GL (Fin n) R), TauCeti.classifyingSpace (GL (Fin (n + 1)) R)) :=
  (stabilizeGLHom R n).classifyingSpaceMap

/-- Exact agreement of `stabilizeGLHom R n` with `TauCeti.stabilizeGL R (Nat.le_add_right n 1)`
(`\label{prop:sc_simp_block_stabilize_properties}`). -/
theorem stabilizeGLHom_eq_stabilizeGL (R : Type*) [CommRing R] (n : ℕ) :
    stabilizeGLHom R n = TauCeti.stabilizeGL R (Nat.le_add_right n 1) := by
  ext A i j
  rw [TauCeti.stabilizeGL_eq_reindexGL_fromBlocksGL]
  rfl

/-- Injectivity of `stabilizeGLHom R n` (`\label{prop:sc_simp_block_stabilize_properties}`). -/
theorem stabilizeGLHom_injective (R : Type*) [CommRing R] (n : ℕ) :
    Function.Injective (stabilizeGLHom R n) := by
  rw [stabilizeGLHom_eq_stabilizeGL]
  exact TauCeti.stabilizeGL_injective (Nat.le_add_right n 1)

/-- Determinant invariance $\det(\mathrm{stab}_n(A)) = \det A$
(`\label{prop:sc_simp_block_stabilize_properties}`). -/
@[simp] theorem det_stabilizeGLHom (R : Type*) [CommRing R] (n : ℕ) (A : GL (Fin n) R) :
    GeneralLinearGroup.det (stabilizeGLHom R n A) = GeneralLinearGroup.det A := by
  rw [stabilizeGLHom_eq_stabilizeGL, TauCeti.det_stabilizeGL]

/-- Ring-homomorphism naturality of `stabilizeGLHom`
(`\label{prop:sc_simp_block_stabilize_properties}`). -/
theorem map_stabilizeGLHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (A : GL (Fin n) R) :
    GeneralLinearGroup.map f (stabilizeGLHom R n A) =
      stabilizeGLHom S n (GeneralLinearGroup.map f A) := by
  change GeneralLinearGroup.map f (blockDirectSumHom R n 1 (A, 1)) =
    blockDirectSumHom S n 1 (GeneralLinearGroup.map f A, 1)
  rw [map_blockDirectSumHom, map_one]

/-- Compatibility of `stabilizeGLHom` with `diagonalTorusHom`
(`\label{prop:sc_simp_block_stabilize_properties}`). -/
@[simp] theorem stabilizeGLHom_diagonalTorusHom (R : Type*) [CommRing R] (n : ℕ)
    (u : Fin n → Rˣ) :
    stabilizeGLHom R n (diagonalTorusHom R n u) =
      diagonalTorusHom R (n + 1) (Sum.elim u 1 ∘ finSumFinEquiv.symm) := by
  change blockDirectSumHom R n 1 (diagonalTorusHom R n u, 1) = _
  rw [← map_one (diagonalTorusHom R 1)]
  exact blockDirectSumHom_diagonalTorusHom R n 1 u 1

/-- Compatibility of `stabilizeGLHom` with `TauCeti.StableGeneralLinearGroup.of`
(`\label{prop:sc_simp_block_stabilize_properties}`). -/
@[simp] theorem stableOf_stabilizeGLHom (R : Type*) [CommRing R] (n : ℕ) (A : GL (Fin n) R) :
    TauCeti.StableGeneralLinearGroup.of R (n + 1) (stabilizeGLHom R n A) =
      TauCeti.StableGeneralLinearGroup.of R n A := by
  rw [stabilizeGLHom_eq_stabilizeGL, TauCeti.StableGeneralLinearGroup.of_stabilizeGL]

/-- Compatibility of `stabilizeGLHom` with `TauCeti.AlgebraicK1.mk`
(`\label{prop:sc_simp_block_stabilize_properties}`). -/
@[simp] theorem algebraicK1Mk_stabilizeGLHom (R : Type*) [CommRing R] (n : ℕ) (A : GL (Fin n) R) :
    TauCeti.AlgebraicK1.mk R (n + 1) (stabilizeGLHom R n A) =
      TauCeti.AlgebraicK1.mk R n A := by
  rw [stabilizeGLHom_eq_stabilizeGL, TauCeti.AlgebraicK1.mk_stabilizeGL]

/-! #### Classifying-Space Cohomology, Homology, and First-Homology Bridges -/

/-- Canonical isomorphism $H^d(B\mathrm{GL}_n(R), M) \cong H^d(\mathrm{GL}_n(R), M)$
(`\label{def:sc_simp_block_and_stabilize}`). -/
@[expose]
noncomputable def glClassifyingCohomologyIso (k R M : Type u) [CommRing k] [CommRing R]
    [AddCommGroup M] [Module k M] (n d : ℕ) :
    (TopCat.of (TauCeti.classifyingSpace (GL (Fin n) R))).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) d ≅
      groupCohomology (Rep.trivial k (GL (Fin n) R) M) d :=
  TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology k (GL (Fin n) R) M d

/-- Canonical isomorphism $H^d(BT_n(R), M) \cong H^d(T_n(R), M)$
(`\label{def:sc_simp_block_and_stabilize}`). -/
@[expose]
noncomputable def torusClassifyingCohomologyIso (k R M : Type u) [CommRing k] [CommRing R]
    [AddCommGroup M] [Module k M] (n d : ℕ) :
    (TopCat.of (TauCeti.classifyingSpace (Fin n → Rˣ))).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) d ≅
      groupCohomology (Rep.trivial k (Fin n → Rˣ) M) d :=
  TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology k (Fin n → Rˣ) M d

/-- Canonical isomorphism $H_d(B\mathrm{GL}_n(R), k) \cong H_d(\mathrm{GL}_n(R), k)$
(`\label{def:sc_simp_block_and_stabilize}`). -/
@[expose]
noncomputable def glClassifyingHomologyIso (k R : Type u) [CommRing k] [CommRing R] (n d : ℕ) :
    ((TauCeti.singularChains k).obj
      (TopCat.of (TauCeti.classifyingSpace (GL (Fin n) R)))).homology d ≅
      groupHomology (Rep.trivial k (GL (Fin n) R) k) d :=
  TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology k (GL (Fin n) R) d

/-- Canonical isomorphism $H_d(BT_n(R), k) \cong H_d(T_n(R), k)$
(`\label{def:sc_simp_block_and_stabilize}`). -/
@[expose]
noncomputable def torusClassifyingHomologyIso (k R : Type u) [CommRing k] [CommRing R] (n d : ℕ) :
    ((TauCeti.singularChains k).obj
      (TopCat.of (TauCeti.classifyingSpace (Fin n → Rˣ)))).homology d ≅
      groupHomology (Rep.trivial k (Fin n → Rˣ) k) d :=
  TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology k (Fin n → Rˣ) d

/-- Integral first-homology equivalence $H_1(B\mathrm{GL}_n(R), \mathbb{Z}) \simeq+
H_1(\mathrm{GL}_n(R), \mathbb{Z})$ (`\label{def:sc_simp_block_and_stabilize}`). -/
@[expose]
noncomputable def glClassifyingFirstHomologyEquiv (R : Type) [CommRing R] (n : ℕ) :
    ((TauCeti.singularChains ℤ).obj
      (TopCat.of (TauCeti.classifyingSpace (GL (Fin n) R)))).homology 1 ≃+
      groupHomology (Rep.trivial ℤ (GL (Fin n) R) ℤ) 1 :=
  TauCeti.classifyingSpaceFirstHomologyAddEquivGroupHomology (GL (Fin n) R)

/-- Integral first-homology equivalence $H_1(BT_n(R), \mathbb{Z}) \simeq+
H_1(T_n(R), \mathbb{Z})$ (`\label{def:sc_simp_block_and_stabilize}`). -/
@[expose]
noncomputable def torusClassifyingFirstHomologyEquiv (R : Type) [CommRing R] (n : ℕ) :
    ((TauCeti.singularChains ℤ).obj
      (TopCat.of (TauCeti.classifyingSpace (Fin n → Rˣ)))).homology 1 ≃+
      groupHomology (Rep.trivial ℤ (Fin n → Rˣ) ℤ) 1 :=
  TauCeti.classifyingSpaceFirstHomologyAddEquivGroupHomology (Fin n → Rˣ)

/-- Cohomology naturality along `diagonalTorusHom`
(`\label{thm:sc_simp_classifying_naturality}`). -/
theorem glClassifyingCohomologyIso_diagonalTorus_naturality (k R M : Type u) [CommRing k]
    [CommRing R] [AddCommGroup M] [Module k M] (n d : ℕ) :
    TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k M)
        (TopCat.ofHom (diagonalTorusClassifyingMap R n)) d ≫
      (torusClassifyingCohomologyIso k R M n d).hom =
    (glClassifyingCohomologyIso k R M n d).hom ≫
      groupCohomology.map (diagonalTorusHom R n)
        (A := Rep.trivial k (GL (Fin n) R) M) (B := Rep.trivial k (Fin n → Rˣ) M)
        (𝟙 (Rep.trivial k (Fin n → Rˣ) M)) d :=
  (diagonalTorusHom R n).classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality k M d

/-- Cohomology naturality along `blockDirectSumHom`
(`\label{thm:sc_simp_classifying_naturality}`). -/
theorem glClassifyingCohomologyIso_blockDirectSum_naturality (k R M : Type u) [CommRing k]
    [CommRing R] [AddCommGroup M] [Module k M] (n m d : ℕ) :
    TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k M)
        (TopCat.ofHom (blockDirectSumClassifyingMap R n m)) d ≫
      (TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology k
        (GL (Fin n) R × GL (Fin m) R) M d).hom =
    (glClassifyingCohomologyIso k R M (n + m) d).hom ≫
      groupCohomology.map (blockDirectSumHom R n m)
        (A := Rep.trivial k (GL (Fin (n + m)) R) M)
        (B := Rep.trivial k (GL (Fin n) R × GL (Fin m) R) M)
        (𝟙 (Rep.trivial k (GL (Fin n) R × GL (Fin m) R) M)) d :=
  (blockDirectSumHom R n m).classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality
    k M d

/-- Cohomology naturality along `stabilizeGLHom` (`\label{thm:sc_simp_classifying_naturality}`). -/
theorem glClassifyingCohomologyIso_stabilize_naturality (k R M : Type u) [CommRing k]
    [CommRing R] [AddCommGroup M] [Module k M] (n d : ℕ) :
    TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k M)
        (TopCat.ofHom (stabilizeGLClassifyingMap R n)) d ≫
      (glClassifyingCohomologyIso k R M n d).hom =
    (glClassifyingCohomologyIso k R M (n + 1) d).hom ≫
      groupCohomology.map (stabilizeGLHom R n)
        (A := Rep.trivial k (GL (Fin (n + 1)) R) M) (B := Rep.trivial k (GL (Fin n) R) M)
        (𝟙 (Rep.trivial k (GL (Fin n) R) M)) d :=
  (stabilizeGLHom R n).classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality k M d

/-- Homology naturality along `diagonalTorusHom` (`\label{thm:sc_simp_classifying_naturality}`). -/
theorem glClassifyingHomologyIso_diagonalTorus_naturality (k R : Type u) [CommRing k]
    [CommRing R] (n d : ℕ) :
    HomologicalComplex.homologyMap
        ((TauCeti.singularChains k).map (TopCat.ofHom (diagonalTorusClassifyingMap R n))) d ≫
      (glClassifyingHomologyIso k R n d).hom =
    (torusClassifyingHomologyIso k R n d).hom ≫
      groupHomology.map (diagonalTorusHom R n)
        (A := Rep.trivial k (Fin n → Rˣ) k) (B := Rep.trivial k (GL (Fin n) R) k)
        (𝟙 (Rep.trivial k (Fin n → Rˣ) k)) d :=
  (diagonalTorusHom R n).classifyingSpaceSingularHomologyIsoGroupHomology_hom_naturality k d

/-- Homology naturality along `blockDirectSumHom` (`\label{thm:sc_simp_classifying_naturality}`). -/
theorem glClassifyingHomologyIso_blockDirectSum_naturality (k R : Type u) [CommRing k]
    [CommRing R] (n m d : ℕ) :
    HomologicalComplex.homologyMap
        ((TauCeti.singularChains k).map (TopCat.ofHom (blockDirectSumClassifyingMap R n m))) d ≫
      (glClassifyingHomologyIso k R (n + m) d).hom =
    (TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology k
        (GL (Fin n) R × GL (Fin m) R) d).hom ≫
      groupHomology.map (blockDirectSumHom R n m)
        (A := Rep.trivial k (GL (Fin n) R × GL (Fin m) R) k)
        (B := Rep.trivial k (GL (Fin (n + m)) R) k)
        (𝟙 (Rep.trivial k (GL (Fin n) R × GL (Fin m) R) k)) d :=
  (blockDirectSumHom R n m).classifyingSpaceSingularHomologyIsoGroupHomology_hom_naturality k d

/-- Homology naturality along `stabilizeGLHom` (`\label{thm:sc_simp_classifying_naturality}`). -/
theorem glClassifyingHomologyIso_stabilize_naturality (k R : Type u) [CommRing k]
    [CommRing R] (n d : ℕ) :
    HomologicalComplex.homologyMap
        ((TauCeti.singularChains k).map (TopCat.ofHom (stabilizeGLClassifyingMap R n))) d ≫
      (glClassifyingHomologyIso k R (n + 1) d).hom =
    (glClassifyingHomologyIso k R n d).hom ≫
      groupHomology.map (stabilizeGLHom R n)
        (A := Rep.trivial k (GL (Fin n) R) k) (B := Rep.trivial k (GL (Fin (n + 1)) R) k)
        (𝟙 (Rep.trivial k (GL (Fin n) R) k)) d :=
  (stabilizeGLHom R n).classifyingSpaceSingularHomologyIsoGroupHomology_hom_naturality k d

/-- First-homology naturality under `stabilizeGLHom` and `glClassifyingFirstHomologyEquiv`
(`\label{thm:sc_simp_classifying_naturality}`). -/
theorem glClassifyingFirstHomology_stabilize_naturality (R : Type) [CommRing R] (n : ℕ)
    (z : ((TauCeti.singularChains ℤ).obj
      (TopCat.of (TauCeti.classifyingSpace (GL (Fin n) R)))).homology 1) :
    TauCeti.classifyingSpaceFirstHomologyAddEquiv (GL (Fin (n + 1)) R)
        ((HomologicalComplex.homologyMap
          ((TauCeti.singularChains ℤ).map (TopCat.ofHom (stabilizeGLClassifyingMap R n))) 1).hom
          z) =
      (Group.Abelianization.map (stabilizeGLHom R n)).toAdditive
        (TauCeti.classifyingSpaceFirstHomologyAddEquiv (GL (Fin n) R) z) ∧
      glClassifyingFirstHomologyEquiv R n z =
        TauCeti.classifyingSpaceFirstHomologyAddEquivGroupHomology (GL (Fin n) R) z :=
  ⟨TauCeti.classifyingSpaceFirstHomologyAddEquiv_homologyMap (stabilizeGLHom R n) z, rfl⟩

/-- First-homology naturality under `diagonalTorusHom` and `torusClassifyingFirstHomologyEquiv`
(`\label{thm:sc_simp_classifying_naturality}`). -/
theorem glClassifyingFirstHomology_diagonalTorus_naturality (R : Type) [CommRing R] (n : ℕ)
    (z : ((TauCeti.singularChains ℤ).obj
      (TopCat.of (TauCeti.classifyingSpace (Fin n → Rˣ)))).homology 1) :
    TauCeti.classifyingSpaceFirstHomologyAddEquiv (GL (Fin n) R)
        ((HomologicalComplex.homologyMap
          ((TauCeti.singularChains ℤ).map (TopCat.ofHom (diagonalTorusClassifyingMap R n))) 1).hom
          z) =
      (Group.Abelianization.map (diagonalTorusHom R n)).toAdditive
        (TauCeti.classifyingSpaceFirstHomologyAddEquiv (Fin n → Rˣ) z) ∧
      torusClassifyingFirstHomologyEquiv R n z =
        TauCeti.classifyingSpaceFirstHomologyAddEquivGroupHomology (Fin n → Rˣ) z :=
  ⟨TauCeti.classifyingSpaceFirstHomologyAddEquiv_homologyMap (diagonalTorusHom R n) z, rfl⟩

/-! ### 3. Concrete Localization and Arithmetic Torus/Weyl Witnesses -/

/-- Canonical localization ring homomorphism $\mathbb{Z}[1/3] \to \mathbb{Q}$
(`\label{prop:sc_simp_torus_weyl_witnesses}`). -/
@[expose]
noncomputable def zInv3ToRat : Localization.Away (3 : ℤ) →+* ℚ :=
  IsLocalization.Away.lift (3 : ℤ)
    (show IsUnit (algebraMap ℤ ℚ (3 : ℤ)) from isUnit_iff_exists_inv.mpr ⟨1 / 3, by norm_num⟩)

/-- Fundamental invertible element $3 \in \mathbb{Z}[1/3]^\times$
(`\label{prop:sc_simp_torus_weyl_witnesses}`). -/
@[expose]
noncomputable def zInv3ThreeUnit : (Localization.Away (3 : ℤ))ˣ where
  val := algebraMap ℤ (Localization.Away (3 : ℤ)) 3
  inv := IsLocalization.Away.invSelf (S := Localization.Away (3 : ℤ)) (3 : ℤ)
  val_inv := IsLocalization.Away.mul_invSelf (3 : ℤ)
  inv_val := by
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf (3 : ℤ)

/-- Rational value of `zInv3ThreeUnit` under `zInv3ToRat` is $3$
(`\label{prop:sc_simp_torus_weyl_witnesses}`). -/
@[simp] theorem zInv3ToRat_threeUnit :
    zInv3ToRat (zInv3ThreeUnit : Localization.Away (3 : ℤ)) = (3 : ℚ) := by
  change zInv3ToRat (algebraMap ℤ (Localization.Away (3 : ℤ)) 3) = 3
  rw [zInv3ToRat, IsLocalization.Away.lift_eq]
  norm_num

/-- Unit-level evaluation of `zInv3ToRat` on `zInv3ThreeUnit`
(`\label{prop:sc_simp_torus_weyl_witnesses}`). -/
theorem map_zInv3ThreeUnit :
    (Units.map zInv3ToRat.toMonoidHom zInv3ThreeUnit : ℚˣ).val = (3 : ℚ) :=
  zInv3ToRat_threeUnit

/-- **Concrete Torus & Weyl Witness 1 on $\mathrm{GL}_2(\mathbb{Z}[1/3])$**: $\mathrm{diag}(3, 9)$
has rational determinant $27$, rational trace $12$, distinct Weyl swap conjugate
$\mathrm{diag}(9, 3) \neq \mathrm{diag}(3, 9)$, and equals
$\oplus_{1,1}(\mathrm{diag}(3), \mathrm{diag}(9))$ (`\label{prop:sc_simp_torus_weyl_witnesses}`). -/
private theorem torus_weyl_gl2_zInv3_witness :
    zInv3ToRat (GeneralLinearGroup.det (diagonalTorusHom (Localization.Away (3 : ℤ)) 2
        ![zInv3ThreeUnit, zInv3ThreeUnit ^ 2]) : Localization.Away (3 : ℤ)) = 27 ∧
      zInv3ToRat (Matrix.trace (diagonalTorusHom (Localization.Away (3 : ℤ)) 2
        ![zInv3ThreeUnit, zInv3ThreeUnit ^ 2] :
          Matrix (Fin 2) (Fin 2) (Localization.Away (3 : ℤ)))) = 12 ∧
      weylPermHom (Localization.Away (3 : ℤ)) 2 (Equiv.swap 0 1) *
          diagonalTorusHom (Localization.Away (3 : ℤ)) 2 ![zInv3ThreeUnit, zInv3ThreeUnit ^ 2] *
          (weylPermHom (Localization.Away (3 : ℤ)) 2 (Equiv.swap 0 1))⁻¹ ≠
        diagonalTorusHom (Localization.Away (3 : ℤ)) 2 ![zInv3ThreeUnit, zInv3ThreeUnit ^ 2] ∧
      blockDirectSumHom (Localization.Away (3 : ℤ)) 1 1
          (diagonalTorusHom (Localization.Away (3 : ℤ)) 1 ![zInv3ThreeUnit],
            diagonalTorusHom (Localization.Away (3 : ℤ)) 1 ![zInv3ThreeUnit ^ 2]) =
        diagonalTorusHom (Localization.Away (3 : ℤ)) 2 ![zInv3ThreeUnit, zInv3ThreeUnit ^ 2] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [det_diagonalTorusHom, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Units.val_mul,
      Units.val_pow_eq_pow_val, map_mul, map_pow, zInv3ToRat_threeUnit]
    norm_num
  · rw [trace_diagonalTorusHom, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Units.val_pow_eq_pow_val, map_add, map_pow, zInv3ToRat_threeUnit]
    norm_num
  · intro heq
    rw [weylPermHom_conj_diagonalTorusHom] at heq
    have h0 := congrFun (diagonalTorusHom_injective (Localization.Away (3 : ℤ)) 2 heq) 0
    have hswap : (![zInv3ThreeUnit, zInv3ThreeUnit ^ 2] ∘ ⇑(Equiv.swap (0 : Fin 2) 1).symm) 0 =
        zInv3ThreeUnit ^ 2 := rfl
    rw [hswap] at h0
    have hq := congrArg (fun u : (Localization.Away (3 : ℤ))ˣ ↦
      zInv3ToRat (u : Localization.Away (3 : ℤ))) h0
    simp only [Matrix.cons_val_zero, Units.val_pow_eq_pow_val, map_pow, zInv3ToRat_threeUnit] at hq
    norm_num at hq
  · rw [blockDirectSumHom_diagonalTorusHom]
    congr 1
    funext i
    fin_cases i
    · rfl
    · rfl

/-- **Concrete Torus & Stabilization Witness 2 on $\mathrm{GL}_3(\mathbb{Q})$**:
$\mathrm{stab}_2(\mathrm{diag}(2, 5))$ has determinant $10$ and trace $8$, while
$w_3(\mathrm{swap}(0, 2))$ has determinant $-1$ (`\label{prop:sc_simp_torus_weyl_witnesses}`). -/
private theorem torus_weyl_gl3_rat_witness :
    ∃ (u : Fin 2 → ℚˣ),
      (GeneralLinearGroup.det (stabilizeGLHom ℚ 2 (diagonalTorusHom ℚ 2 u)) : ℚ) = 10 ∧
        Matrix.trace (stabilizeGLHom ℚ 2 (diagonalTorusHom ℚ 2 u) : Matrix (Fin 3) (Fin 3) ℚ) =
          8 ∧
        (GeneralLinearGroup.det (weylPermHom ℚ 3 (Equiv.swap 0 2)) : ℚ) = -1 := by
  let u2 : ℚˣ := Units.mk0 2 (by norm_num)
  let u5 : ℚˣ := Units.mk0 5 (by norm_num)
  refine ⟨![u2, u5], ?_, ?_, ?_⟩
  · rw [det_stabilizeGLHom, det_diagonalTorusHom, Fin.prod_univ_two]
    simp [u2, u5]
    norm_num
  · rw [stabilizeGLHom_diagonalTorusHom, trace_diagonalTorusHom, Fin.sum_univ_three]
    have e0 : (0 : Fin 3) = finSumFinEquiv (m := 2) (n := 1) (Sum.inl 0) := by decide
    have e1 : (1 : Fin 3) = finSumFinEquiv (m := 2) (n := 1) (Sum.inl 1) := by decide
    have e2 : (2 : Fin 3) = finSumFinEquiv (m := 2) (n := 1) (Sum.inr 0) := by decide
    rw [e0, e1, e2]
    simp [u2, u5]
    norm_num
  · rw [det_weylPermHom, Equiv.Perm.sign_swap (by decide)]
    norm_num

end PaperLib.NumberTheory.Iwasawa.SouleChern.Simplicial

end
