module

public import PaperLib.AlgebraicGeometry.LineBundle.GeneratingSection.LinearMap
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Equality

/-!
# Universal Twisting Sheaf on `Proj (Sym_R M)` and Local Chart Lifting

Over a commutative ring $R$ and an $R$-module $M$, this module constructs the invertible
tautological twisting sheaf $\mathcal{O}_{\mathbb{P}(M)}(1)$ on
$\mathbb{P}(M) = \mathrm{Proj}(\mathrm{Sym}_R M)$ together with its canonical basepoint-free
$R$-linear map $\alpha_M : M \to \Gamma(\mathbb{P}(M), \mathcal{O}(1))$, and builds the local
coordinate chart morphisms $X_{v(m)} \to \mathrm{Proj}(\mathrm{Sym}_R M)$ for any basepoint-free
linear system $(\mathcal{L}, v)$ on an $R$-scheme $X$, proving agreement on all pairwise overlaps
$X_{v(m_1)} \cap X_{v(m_2)}$.

## Main declarations

* `TauCeti.AlgebraicGeometry.symTwistingOne`,
  `TauCeti.AlgebraicGeometry.symUniversalLinearMap`, and
  `TauCeti.AlgebraicGeometry.symUniversalPair`: the tautological invertible sheaf $\mathcal{O}(1)$
  on $\mathrm{Proj}(\mathrm{Sym}_R M)$, its canonical linear map $\alpha_M$, and the universal
  generating pair $(\mathcal{O}(1), \alpha_M)$.
* `TauCeti.AlgebraicGeometry.away_sym_ringHom_ext`: ring-homomorphism extensionality out of
  $(\mathrm{Sym}_R M)_{(\iota(m_0))}$ on scalars $r \in R$ and degree-zero generator ratios.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionRatio`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.overlapRatioUnit`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.overlapRatioUnit_val`, and
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.overlapRatioUnit_inv`: unique coordinate ratio regular
  functions and transition units on nonvanishing loci.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.chartSymRingHom`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.chartAwayHom`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.existsUnique_chartAwayHom`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.chartMorphism`, and
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.homOfLE_chartMorphism_eq`: local chart homomorphisms
  and scheme morphisms to $\mathrm{Proj}(\mathrm{Sym}_R M)$ agreeing on overlaps.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry HomogeneousLocalization

universe u

namespace TauCeti.AlgebraicGeometry

/-! ### Universal twisting sheaf on `Proj (Sym_R M)` and local chart lifting -/

section UniversalAndCharts

variable (R M : Type u) [CommRing R] [AddCommMonoid M] [Module R M]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R M

/-- The invertible tautological twisting sheaf
$\mathcal{O}_{\mathrm{Proj}(\mathrm{Sym}_R M)}(1)$. -/
def symTwistingOne : InvertibleSheaf (Proj 𝒜) := ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩

/-- The underlying $\mathcal{O}_{\mathrm{Proj}(\mathrm{Sym}_R M)}$-module of
`symTwistingOne R M` is `Proj.twistingSheaf 𝒜 1`. -/
theorem symTwistingOne_obj : (symTwistingOne R M).obj = Proj.twistingSheaf 𝒜 1 := rfl

/-- The canonical $R$-linear map $\alpha_M : M \to \Gamma(\mathrm{Proj}(\mathrm{Sym}_R M),
\mathcal{O}(1))$ sending $m \in M$ to $\iota(m) / 1$. -/
def symUniversalLinearMap : M →ₗ[R] Γ((symTwistingOne R M).obj, ⊤) where
  toFun m := Proj.toTwistingSheaf 𝒜 (rfl : ((1 : ℕ) : ℤ) = 1) ⊤
    ⟨SymmetricAlgebra.ι R M m, TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m⟩
  map_add' m₁ m₂ :=
    (congrArg (Proj.toTwistingSheaf 𝒜 (rfl : ((1 : ℕ) : ℤ) = 1) ⊤)
      (Subtype.ext (map_add _ m₁ m₂))).trans (map_add _ _ _)
  map_smul' r m := by
    rw [RingHom.id_apply]
    exact (congrArg (Proj.toTwistingSheaf 𝒜 (rfl : ((1 : ℕ) : ℤ) = 1) ⊤)
      (Subtype.ext (map_smul _ r m))).trans
      (TauCeti.SymmetricAlgebra.toTwistingSheaf_top_smul (rfl : ((1 : ℕ) : ℤ) = 1) r _)

/-- Evaluation of `symUniversalLinearMap R M` on `m : M`. -/
theorem symUniversalLinearMap_apply (m : M) :
    symUniversalLinearMap R M m =
      Proj.toTwistingSheaf 𝒜 (rfl : ((1 : ℕ) : ℤ) = 1) ⊤
        ⟨SymmetricAlgebra.ι R M m, TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m⟩ := rfl

/-- The nonvanishing locus of $\alpha_M(m)$ is $D_+(\iota(m))$. -/
@[simp, grind =]
theorem nonvanishingLocus_symUniversalLinearMap (m : M) :
    (symTwistingOne R M).obj.nonvanishingLocus (symUniversalLinearMap R M m) =
      Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m) :=
  Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
    (SymmetricAlgebra.ι R M) (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M)
    (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M id (by simp))
    1 ⟨SymmetricAlgebra.ι R M m, TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m⟩

/-- The tautological linear map $\alpha_M$ on $\mathrm{Proj}(\mathrm{Sym}_R M)$ is
basepoint-free. -/
theorem isGeneratingLinearMap_symUniversalLinearMap :
    (symTwistingOne R M).IsGeneratingLinearMap R (symUniversalLinearMap R M) := by
  rw [InvertibleSheaf.isGeneratingLinearMap_iff]
  simp only [nonvanishingLocus_symUniversalLinearMap]
  exact TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M id (by simp)

/-- The universal generating pair $(\mathcal{O}_{\mathrm{Proj}(\mathrm{Sym}_R M)}(1), \alpha_M)$. -/
def symUniversalPair : GeneratingLinearPair R M (Proj 𝒜) :=
  GeneratingLinearPair.ofIsGenerating R (symUniversalLinearMap R M)
    (isGeneratingLinearMap_symUniversalLinearMap R M)

/-- The underlying invertible sheaf of `symUniversalPair R M` is `symTwistingOne R M`. -/
@[simp]
theorem symUniversalPair_lineBundle : (symUniversalPair R M).lineBundle = symTwistingOne R M := rfl

/-- The underlying linear map of `symUniversalPair R M` is `symUniversalLinearMap R M`. -/
@[simp]
theorem symUniversalPair_linearMap :
    (symUniversalPair R M).linearMap = symUniversalLinearMap R M := rfl

variable {M}

/-- Two ring homomorphisms out of $(\mathrm{Sym}_R M)_{(\iota(m_0))}$ coincide iff they agree on
scalars $r \in R$ and degree-zero generator ratios $\iota(m) / \iota(m_0)$. -/
theorem away_sym_ringHom_ext {B : Type u} [CommRing B] {m₀ : M}
    (φ ψ : Away 𝒜 (SymmetricAlgebra.ι R M m₀) →+* B)
    (h0 : ∀ r : R, φ (algebraMap (𝒜 0) _ (algebraMap R (𝒜 0) r)) =
      ψ (algebraMap (𝒜 0) _ (algebraMap R (𝒜 0) r)))
    (h1 : ∀ m : M,
      φ (Away.mk 𝒜 (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m₀) 1
          (SymmetricAlgebra.ι R M m) (by simp)) =
      ψ (Away.mk 𝒜 (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m₀) 1
          (SymmetricAlgebra.ι R M m) (by simp))) : φ = ψ := by
  let hm₀ := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m₀
  ext z; obtain ⟨d, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hm₀ z
  rw [smul_eq_mul, mul_one] at ha
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    have hmk : Away.mk 𝒜 hm₀ 0 (algebraMap R (SymmetricAlgebra R M) r) (by simp) =
        algebraMap (𝒜 0) _ (algebraMap R (𝒜 0) r) := by
      apply HomogeneousLocalization.val_injective; rw [Away.val_mk]
      have hr : ((algebraMap (𝒜 0) (Away 𝒜 (SymmetricAlgebra.ι R M m₀)))
          (algebraMap R (𝒜 0) r)).val =
          Localization.mk (algebraMap R (SymmetricAlgebra R M) r) 1 :=
        HomogeneousLocalization.val_mk _
      rw [hr]; exact congrArg _ (Subtype.ext (pow_zero _))
    have ha' : Away.mk 𝒜 hm₀ 0 (algebraMap R (SymmetricAlgebra R M) r) _ = _ := hmk
    rw [ha', h0 r]
  | add x y i hx hy ihx ihy =>
    have hadd : Away.mk 𝒜 hm₀ i (x + y) (by simpa using Submodule.add_mem _ hx hy) =
        Away.mk 𝒜 hm₀ i x (by simpa using hx) + Away.mk 𝒜 hm₀ i y (by simpa using hy) := by
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.val_add, Away.val_mk, Away.val_mk, Away.val_mk,
        Localization.add_mk_self]
    have ha' : Away.mk 𝒜 hm₀ i (x + y) _ = _ := hadd
    rw [ha', map_add, map_add, ihx, ihy]
  | mem_mul w hw i x hx ih =>
    obtain ⟨m, rfl⟩ := hw
    have hm := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m
    have hmul : Away.mk 𝒜 hm₀ (i + 1) (SymmetricAlgebra.ι R M m * x)
          (by simpa [add_comm] using SetLike.mul_mem_graded hm hx) =
        Away.mk 𝒜 hm₀ 1 (SymmetricAlgebra.ι R M m) (by simp) *
          Away.mk 𝒜 hm₀ i x (by simpa using hx) := by
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.val_mul, Away.val_mk, Away.val_mk, Away.val_mk,
        Localization.mk_mul]
      exact congrArg _ (Subtype.ext (by
        change _ ^ (i + 1) = _ ^ 1 * _ ^ i; rw [add_comm, pow_add, pow_one]))
    have ha' : Away.mk 𝒜 hm₀ (i + 1) (SymmetricAlgebra.ι R M m * x) _ = _ := hmul
    rw [ha', map_mul, map_mul, h1 m, ih]

namespace InvertibleSheaf

variable {R} {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]

/-- For global sections $s, t \in \Gamma(X, \mathcal{L})$ and $U \le X_s$, the unique regular
function $r \in \Gamma(X, U)$ satisfying $t|_U = r \cdot s|_U$. -/
@[no_expose]
def sectionRatio (L : InvertibleSheaf X) (s t : Γ(L.obj, ⊤)) {U : X.Opens}
    (hU : U ≤ L.obj.nonvanishingLocus s) : Γ(X, U) :=
  (Scheme.Modules.surjective_smul_of_le_nonvanishingLocus
    (s := L.obj.presheaf.map U.leTop.op s)
    (by rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl hU)
    (L.obj.presheaf.map U.leTop.op t)).choose

/-- Defining scalar-multiplication identity $r_{t, s} \cdot s|_U = t|_U$ for `sectionRatio`. -/
@[simp]
theorem sectionRatio_smul (L : InvertibleSheaf X) (s t : Γ(L.obj, ⊤)) {U : X.Opens}
    (hU : U ≤ L.obj.nonvanishingLocus s) :
    sectionRatio L s t hU • L.obj.presheaf.map U.leTop.op s =
      L.obj.presheaf.map U.leTop.op t :=
  (Scheme.Modules.surjective_smul_of_le_nonvanishingLocus
    (s := L.obj.presheaf.map U.leTop.op s)
    (by rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl hU)
    (L.obj.presheaf.map U.leTop.op t)).choose_spec

/-- Uniqueness of `sectionRatio`: any regular function $r \in \Gamma(X, U)$ satisfying
$r \cdot s|_U = t|_U$ equals `sectionRatio L s t hU`. -/
theorem eq_sectionRatio_of_smul_eq (L : InvertibleSheaf X) (s t : Γ(L.obj, ⊤)) {U : X.Opens}
    (hU : U ≤ L.obj.nonvanishingLocus s) {r : Γ(X, U)}
    (hr : r • L.obj.presheaf.map U.leTop.op s = L.obj.presheaf.map U.leTop.op t) :
    r = sectionRatio L s t hU :=
  Scheme.Modules.injective_smul_of_le_nonvanishingLocus
    (s := L.obj.presheaf.map U.leTop.op s)
    (by rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl hU)
    (hr.trans (sectionRatio_smul L s t hU).symm)

/-- The ratio of a global section with itself on $U \le X_s$ is $1$. -/
@[simp]
theorem sectionRatio_self (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) {U : X.Opens}
    (hU : U ≤ L.obj.nonvanishingLocus s) : sectionRatio L s s hU = 1 :=
  (eq_sectionRatio_of_smul_eq L s s hU (one_smul _ _)).symm

/-- `sectionRatio` is additive in the numerator section. -/
theorem sectionRatio_add (L : InvertibleSheaf X) (s t₁ t₂ : Γ(L.obj, ⊤)) {U : X.Opens}
    (hU : U ≤ L.obj.nonvanishingLocus s) :
    sectionRatio L s (t₁ + t₂) hU = sectionRatio L s t₁ hU + sectionRatio L s t₂ hU :=
  (eq_sectionRatio_of_smul_eq L s (t₁ + t₂) hU <| by
    rw [add_smul, sectionRatio_smul, sectionRatio_smul, ← map_add]).symm

/-- `sectionRatio` is $R$-linear in the numerator section. -/
theorem sectionRatio_base_smul (L : InvertibleSheaf X) (s t : Γ(L.obj, ⊤)) (c : R) {U : X.Opens}
    (hU : U ≤ L.obj.nonvanishingLocus s) :
    sectionRatio L s (c • t) hU =
      (X.baseRingToStructurePresheaf R).app (op U) c * sectionRatio L s t hU :=
  (eq_sectionRatio_of_smul_eq L s (c • t) hU <| by
    rw [mul_smul, sectionRatio_smul,
      Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
      Scheme.Modules.presheaf_map_baseRingToStructurePresheaf_smul R L.obj U.leTop c t]).symm

/-- `sectionRatio` commutes with restriction to smaller open subsets $W \le U$. -/
theorem sectionRatio_res (L : InvertibleSheaf X) (s t : Γ(L.obj, ⊤)) {U W : X.Opens}
    (hU : U ≤ L.obj.nonvanishingLocus s) (i : W ⟶ U) :
    X.presheaf.map i.op (sectionRatio L s t hU) = sectionRatio L s t (i.le.trans hU) := by
  refine eq_sectionRatio_of_smul_eq L s t (i.le.trans hU) ?_
  have h := congrArg (L.obj.presheaf.map i.op) (sectionRatio_smul L s t hU)
  rwa [L.obj.map_smul, ← L.obj.presheaf.map_comp_apply, ← L.obj.presheaf.map_comp_apply,
    ← op_comp, Subsingleton.elim (i ≫ U.leTop) W.leTop] at h

/-- The basic open of `sectionRatio L s t hU` inside $U$ is $U \cap X_t$. -/
theorem basicOpen_sectionRatio (L : InvertibleSheaf X) (s t : Γ(L.obj, ⊤)) {U : X.Opens}
    (hU : U ≤ L.obj.nonvanishingLocus s) :
    X.basicOpen (sectionRatio L s t hU) = U ⊓ L.obj.nonvanishingLocus t := by
  have h := congrArg L.obj.nonvanishingLocus (sectionRatio_smul L s t hU)
  rwa [Scheme.Modules.nonvanishingLocus_smul, Scheme.Modules.nonvanishingLocus_map,
    Scheme.Modules.nonvanishingLocus_map, inf_eq_left.mpr hU,
    inf_eq_left.mpr (X.basicOpen_le _)] at h

/-- An isomorphism of invertible sheaves preserves the nonvanishing locus of global sections. -/
theorem nonvanishingLocus_iso_hom_app {L₁ L₂ : InvertibleSheaf X} (φ : L₁ ≅ L₂)
    (s : Γ(L₁.obj, ⊤)) :
    L₂.obj.nonvanishingLocus (φ.hom.hom.app ⊤ s) = L₁.obj.nonvanishingLocus s :=
  Scheme.Modules.nonvanishingLocus_hom_app
    { hom := φ.hom.hom
      inv := φ.inv.hom
      hom_inv_id := congrArg (fun α : L₁ ⟶ L₁ ↦ α.hom) φ.hom_inv_id
      inv_hom_id := congrArg (fun α : L₂ ⟶ L₂ ↦ α.hom) φ.inv_hom_id } s

/-- `sectionRatio` is invariant under isomorphisms of invertible sheaves. -/
theorem sectionRatio_hom_app {L₁ L₂ : InvertibleSheaf X} (φ : L₁ ≅ L₂) (s t : Γ(L₁.obj, ⊤))
    {U : X.Opens} (hU : U ≤ L₁.obj.nonvanishingLocus s) :
    sectionRatio L₂ (φ.hom.hom.app ⊤ s) (φ.hom.hom.app ⊤ t)
      (hU.trans_eq (nonvanishingLocus_iso_hom_app φ s).symm) = sectionRatio L₁ s t hU := by
  apply Eq.symm; refine eq_sectionRatio_of_smul_eq L₂ _ _ _ ?_
  have hnat (u : Γ(L₁.obj, ⊤)) : L₂.obj.presheaf.map U.leTop.op (φ.hom.hom.app ⊤ u) =
      φ.hom.hom.app U (L₁.obj.presheaf.map U.leTop.op u) :=
    (φ.hom.hom.mapPresheaf.naturality_apply U.leTop.op u).symm
  rw [hnat, hnat, ← Scheme.Modules.Hom.app_smul, sectionRatio_smul]

/-- Mutual transition ratio unit in $\Gamma(X, W)^\times$ on $W \le X_{s_1} \cap X_{s_2}$. -/
def overlapRatioUnit (L : InvertibleSheaf X) (s₁ s₂ : Γ(L.obj, ⊤)) {W : X.Opens}
    (h₁ : W ≤ L.obj.nonvanishingLocus s₁) (h₂ : W ≤ L.obj.nonvanishingLocus s₂) : Γ(X, W)ˣ where
  val := sectionRatio L s₂ s₁ h₂
  inv := sectionRatio L s₁ s₂ h₁
  val_inv := Scheme.Modules.injective_smul_of_le_nonvanishingLocus
    (s := L.obj.presheaf.map W.leTop.op s₁)
    (by rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl h₁)
    ((mul_smul _ _ _).trans ((congrArg (_ • ·) (sectionRatio_smul L s₁ s₂ h₁)).trans
      ((sectionRatio_smul L s₂ s₁ h₂).trans (one_smul _ _).symm)))
  inv_val := Scheme.Modules.injective_smul_of_le_nonvanishingLocus
    (s := L.obj.presheaf.map W.leTop.op s₂)
    (by rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl h₂)
    ((mul_smul _ _ _).trans ((congrArg (_ • ·) (sectionRatio_smul L s₂ s₁ h₂)).trans
      ((sectionRatio_smul L s₁ s₂ h₁).trans (one_smul _ _).symm)))

/-- The underlying regular function of `overlapRatioUnit L s₁ s₂ h₁ h₂` is
`sectionRatio L s₂ s₁ h₂`. -/
@[simp, grind =]
theorem overlapRatioUnit_val (L : InvertibleSheaf X) (s₁ s₂ : Γ(L.obj, ⊤)) {W : X.Opens}
    (h₁ : W ≤ L.obj.nonvanishingLocus s₁) (h₂ : W ≤ L.obj.nonvanishingLocus s₂) :
    (overlapRatioUnit L s₁ s₂ h₁ h₂ : Γ(X, W)) = sectionRatio L s₂ s₁ h₂ := rfl

/-- The inverse regular function of `overlapRatioUnit L s₁ s₂ h₁ h₂` is
`sectionRatio L s₁ s₂ h₁`. -/
@[simp, grind =]
theorem overlapRatioUnit_inv (L : InvertibleSheaf X) (s₁ s₂ : Γ(L.obj, ⊤)) {W : X.Opens}
    (h₁ : W ≤ L.obj.nonvanishingLocus s₁) (h₂ : W ≤ L.obj.nonvanishingLocus s₂) :
    (↑(overlapRatioUnit L s₁ s₂ h₁ h₂)⁻¹ : Γ(X, W)) = sectionRatio L s₁ s₂ h₁ := rfl

variable (R) in
/-- On $U_m = X_{v(m)}$, the $R$-algebra homomorphism $\Phi_{v, m} : \mathrm{Sym}_R M \to
\Gamma(X, U_m)$ sending $\iota(m')$ to $r_{m', m}$. -/
def chartSymRingHom (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤)) (m : M) :
    SymmetricAlgebra R M →+* Γ(X, L.obj.nonvanishingLocus (v m)) :=
  let U := L.obj.nonvanishingLocus (v m)
  let _ : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  (SymmetricAlgebra.lift
    ({ toFun := fun m' ↦ sectionRatio L (v m) (v m') le_rfl
       map_add' := fun m₁ m₂ ↦ by rw [map_add, sectionRatio_add]
       map_smul' := fun r m' ↦ by
         rw [RingHom.id_apply, map_smul, sectionRatio_base_smul]; rfl } :
      M →ₗ[R] Γ(X, U))).toRingHom

/-- Value of `chartSymRingHom` on a degree-one generator $\iota(m')$. -/
@[simp]
theorem chartSymRingHom_ι (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤)) (m m' : M) :
    chartSymRingHom R L v m (SymmetricAlgebra.ι R M m') =
      sectionRatio L (v m) (v m') le_rfl := by
  let U := L.obj.nonvanishingLocus (v m)
  let _ : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  exact SymmetricAlgebra.lift_ι_apply _ m'

/-- Compatibility of `chartSymRingHom` with scalars $r \in R$. -/
@[simp]
theorem chartSymRingHom_algebraMap (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤)) (m : M)
    (r : R) :
    chartSymRingHom R L v m (algebraMap R (SymmetricAlgebra R M) r) =
      (X.baseRingToStructurePresheaf R).app (op (L.obj.nonvanishingLocus (v m))) r := by
  let U := L.obj.nonvanishingLocus (v m)
  let _ : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  exact AlgHom.commutes _ r

/-- `chartSymRingHom R L v m` maps $\iota(m)$ to a unit. -/
theorem isUnit_chartSymRingHom_self (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤)) (m : M) :
    IsUnit (chartSymRingHom R L v m (SymmetricAlgebra.ι R M m)) := by
  rw [chartSymRingHom_ι, sectionRatio_self]; exact isUnit_one

variable (R) in
/-- The degree-zero homogeneous localization homomorphism
$\theta_{v, m} : (\mathrm{Sym}_R M)_{(\iota(m))} \to \Gamma(X, X_{v(m)})$
(`\label{lem:lb-generating-iso-unique}`, part (b)). -/
def chartAwayHom (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤)) (m : M) :
    Away 𝒜 (SymmetricAlgebra.ι R M m) →+* Γ(X, L.obj.nonvanishingLocus (v m)) :=
  Away.lift 𝒜 (chartSymRingHom R L v m) (isUnit_chartSymRingHom_self L v m)

/-- Definitional unfolding of `InvertibleSheaf.chartAwayHom` as an `Away.lift`. -/
theorem chartAwayHom_def (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤)) (m : M) :
    chartAwayHom R L v m =
      Away.lift 𝒜 (chartSymRingHom R L v m) (isUnit_chartSymRingHom_self L v m) := rfl

/-- Evaluation of `chartAwayHom` on a homogeneous fraction `Away.mk 𝒜 hm k a ha`. -/
@[simp]
theorem chartAwayHom_mk (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤)) (m : M)
    (k : ℕ) (a : SymmetricAlgebra R M) (ha : a ∈ 𝒜 (k • 1)) :
    chartAwayHom R L v m
        (Away.mk 𝒜 (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m) k a ha) =
      chartSymRingHom R L v m a := by
  have hu : (isUnit_chartSymRingHom_self (R := R) L v m).unit = 1 :=
    Units.ext (by rw [IsUnit.unit_spec, chartSymRingHom_ι, sectionRatio_self, Units.val_one])
  rw [chartAwayHom_def, Away.lift_mk, hu, one_pow, inv_one, Units.val_one, mul_one]

/-- Evaluation of `chartAwayHom` on a degree-zero generator ratio $\iota(m') / \iota(m)$. -/
theorem chartAwayHom_mk_ι (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤)) (m m' : M) :
    chartAwayHom R L v m
        (Away.mk 𝒜 (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m) 1
          (SymmetricAlgebra.ι R M m') (by simp)) =
      sectionRatio L (v m) (v m') le_rfl := by
  rw [chartAwayHom_mk, chartSymRingHom_ι]

/-- Compatibility of `chartAwayHom` with scalars $r \in R$. -/
@[simp]
theorem chartAwayHom_algebraMap (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤)) (m : M) (r : R) :
    chartAwayHom R L v m (algebraMap (𝒜 0) _ (algebraMap R (𝒜 0) r)) =
      (X.baseRingToStructurePresheaf R).app (op (L.obj.nonvanishingLocus (v m))) r := by
  rw [chartAwayHom_def, Away.lift_algebraMap, SetLike.GradeZero.coe_algebraMap,
    chartSymRingHom_algebraMap]

/-- Existence and uniqueness of $\theta_{v, m} : (\mathrm{Sym}_R M)_{(\iota(m))} \to
\Gamma(X, X_{v(m)})$ (`\label{lem:lb-generating-iso-unique}`, part (b)). -/
theorem existsUnique_chartAwayHom (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤)) (m : M) :
    ∃! θ : Away 𝒜 (SymmetricAlgebra.ι R M m) →+* Γ(X, L.obj.nonvanishingLocus (v m)),
      (∀ r : R, θ (algebraMap (𝒜 0) _ (algebraMap R (𝒜 0) r)) =
        (X.baseRingToStructurePresheaf R).app (op (L.obj.nonvanishingLocus (v m))) r) ∧
      ∀ m' : M,
        θ (Away.mk 𝒜 (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m) 1
            (SymmetricAlgebra.ι R M m') (by simp)) •
          L.obj.presheaf.map (L.obj.nonvanishingLocus (v m)).leTop.op (v m) =
        L.obj.presheaf.map (L.obj.nonvanishingLocus (v m)).leTop.op (v m') :=
  ⟨chartAwayHom R L v m,
    ⟨chartAwayHom_algebraMap L v m, fun m' ↦ by rw [chartAwayHom_mk_ι, sectionRatio_smul]⟩,
    fun θ ⟨hθ0, hθ1⟩ ↦ away_sym_ringHom_ext R θ (chartAwayHom R L v m)
      (fun r ↦ (hθ0 r).trans (chartAwayHom_algebraMap L v m r).symm)
      fun m' ↦ (eq_sectionRatio_of_smul_eq L (v m) (v m') le_rfl (hθ1 m')).trans
        (chartAwayHom_mk_ι L v m m').symm⟩

variable (R) in
/-- The local chart morphism $X_{v(m)} \to \mathrm{Proj}(\mathrm{Sym}_R M)$ factoring through
$D_+(\iota(m))$. -/
def chartMorphism (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤)) (m : M) :
    (L.obj.nonvanishingLocus (v m)).toScheme ⟶ Proj 𝒜 :=
  (L.obj.nonvanishingLocus (v m)).toSpecΓ ≫
    Spec.map (CommRingCat.ofHom (chartAwayHom R L v m)) ≫
    Proj.awayι 𝒜 (SymmetricAlgebra.ι R M m)
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m) Nat.one_pos

/-- Definitional unfolding of `InvertibleSheaf.chartMorphism`. -/
theorem chartMorphism_def (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤)) (m : M) :
    chartMorphism R L v m =
      (L.obj.nonvanishingLocus (v m)).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (chartAwayHom R L v m)) ≫
        Proj.awayι 𝒜 (SymmetricAlgebra.ι R M m)
          (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m) Nat.one_pos := rfl

/-- Each local chart morphism $X_{v(m)} \to \mathrm{Proj}(\mathrm{Sym}_R M)$ is a morphism over
$\mathrm{Spec}\,R$. -/
@[reassoc]
theorem chartMorphism_projToSpec (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤)) (m : M) :
    chartMorphism R L v m ≫ TauCeti.SymmetricAlgebra.projToSpec R M =
      (L.obj.nonvanishingLocus (v m)).ι ≫ (X ↘ Spec (.of R)) := by
  let U := L.obj.nonvanishingLocus (v m)
  rw [chartMorphism_def, Category.assoc, Category.assoc,
    TauCeti.SymmetricAlgebra.awayι_projToSpec, ← Spec.map_comp]
  have hring : CommRingCat.ofHom
        ((fromZeroRingHom 𝒜 (Submonoid.powers (SymmetricAlgebra.ι R M m))).comp
          (algebraMap R (𝒜 0))) ≫ CommRingCat.ofHom (chartAwayHom R L v m) =
      CommRingCat.ofHom (Scheme.Modules.baseRingToGlobalSections R X) ≫
        X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op := by
    apply CommRingCat.hom_ext; ext r
    exact (chartAwayHom_algebraMap L v m r).trans (by
      rw [Scheme.baseRingToStructurePresheaf_app]; rfl)
  rw [hring, Spec.map_comp, ← Category.assoc, Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top,
    Category.assoc]
  have hglob : X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (Scheme.Modules.baseRingToGlobalSections R X)) = X ↘ Spec (.of R) := by
    have hb : CommRingCat.ofHom (Scheme.Modules.baseRingToGlobalSections R X) =
        (Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appTop := by
      apply CommRingCat.hom_ext; ext r
      rw [CommRingCat.hom_ofHom, Scheme.Modules.baseRingToGlobalSections_apply]; rfl
    rw [hb, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv (CommRingCat.of R), Category.comp_id]
  rw [hglob]

/-- The preimage of $D_+(\iota(m'))$ under the chart morphism on $X_{v(m)}$ is the restriction
of $X_{v(m')}$ to $X_{v(m)}$. -/
theorem chartMorphism_preimage_basicOpen_ι (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤))
    (m m' : M) :
    chartMorphism R L v m ⁻¹ᵁ Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m') =
      (L.obj.nonvanishingLocus (v m)).ι ⁻¹ᵁ L.obj.nonvanishingLocus (v m') := by
  let hm := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m
  let hm' := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m'
  rw [chartMorphism_def, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen 𝒜 hm Nat.one_pos hm' Nat.one_pos, SpecMap_preimage_basicOpen]
  have helem : Away.isLocalizationElem hm hm' =
      Away.mk 𝒜 hm 1 (SymmetricAlgebra.ι R M m') (by simp) :=
    HomogeneousLocalization.val_injective _ (by rw [Away.val_mk, Away.val_mk]; simp only [pow_one])
  change (L.obj.nonvanishingLocus (v m)).toSpecΓ ⁻¹ᵁ
      PrimeSpectrum.basicOpen (chartAwayHom R L v m (Away.isLocalizationElem hm hm')) = _
  rw [helem, chartAwayHom_mk_ι, Scheme.Opens.toSpecΓ_preimage_basicOpen, basicOpen_sectionRatio]
  ext ⟨x, hx⟩; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩

/-- On every overlap $X_{v(m_1)} \cap X_{v(m_2)}$, the induced chart morphisms agree
(`\label{lem:lb-generating-iso-unique}`, part (b)). -/
theorem homOfLE_chartMorphism_eq (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤)) (m₁ m₂ : M) :
    let U₁ := L.obj.nonvanishingLocus (v m₁)
    let U₂ := L.obj.nonvanishingLocus (v m₂)
    X.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ chartMorphism R L v m₁ =
      X.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂) ≫ chartMorphism R L v m₂ := by
  intro U₁ U₂
  let W := U₁ ⊓ U₂; let i₁ : W ⟶ U₁ := homOfLE inf_le_left; let i₂ : W ⟶ U₂ := homOfLE inf_le_right
  let hm₁ := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m₁
  let hm₂ := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m₂
  let φ₁ := (X.presheaf.map i₁.op).hom.comp (chartSymRingHom R L v m₁)
  let φ₂ := (X.presheaf.map i₂.op).hom.comp (chartSymRingHom R L v m₂)
  have hu₁ : IsUnit (φ₁ (SymmetricAlgebra.ι R M m₁)) :=
    (isUnit_chartSymRingHom_self L v m₁).map (X.presheaf.map i₁.op).hom
  have hu₂ : IsUnit (φ₂ (SymmetricAlgebra.ι R M m₂)) :=
    (isUnit_chartSymRingHom_self L v m₂).map (X.presheaf.map i₂.op).hom
  have h1 : X.homOfLE (inf_le_left : W ≤ U₁) ≫ chartMorphism R L v m₁ =
      W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Away.lift 𝒜 φ₁ hu₁)) ≫
        Proj.awayι 𝒜 _ hm₁ Nat.one_pos := by
    rw [chartMorphism_def, ← Category.assoc,
      ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map W U₁ inf_le_left,
      Category.assoc, ← Spec.map_comp_assoc]
    congr 2; apply congrArg Spec.map; apply CommRingCat.hom_ext
    exact RingHom.comp_homogeneousLocalizationAwayLift (X.presheaf.map i₁.op).hom _ _
  have h2 : X.homOfLE (inf_le_right : W ≤ U₂) ≫ chartMorphism R L v m₂ =
      W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Away.lift 𝒜 φ₂ hu₂)) ≫
        Proj.awayι 𝒜 _ hm₂ Nat.one_pos := by
    rw [chartMorphism_def, ← Category.assoc,
      ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map W U₂ inf_le_right,
      Category.assoc, ← Spec.map_comp_assoc]
    congr 2; apply congrArg Spec.map; apply CommRingCat.hom_ext
    exact RingHom.comp_homogeneousLocalizationAwayLift (X.presheaf.map i₂.op).hom _ _
  rw [h1, h2]; congr 1
  let c : Γ(X, W)ˣ := overlapRatioUnit L (v m₁) (v m₂) inf_le_left inf_le_right
  have hc_gen (m : M) :
      φ₂ (SymmetricAlgebra.ι R M m) = (c : Γ(X, W)) * φ₁ (SymmetricAlgebra.ι R M m) := by
    change X.presheaf.map i₂.op (chartSymRingHom R L v m₂ (SymmetricAlgebra.ι R M m)) =
      sectionRatio L (v m₂) (v m₁) inf_le_right *
        X.presheaf.map i₁.op (chartSymRingHom R L v m₁ (SymmetricAlgebra.ι R M m))
    rw [chartSymRingHom_ι, chartSymRingHom_ι, sectionRatio_res, sectionRatio_res]
    exact (eq_sectionRatio_of_smul_eq L (v m₂) (v m) inf_le_right <| by
      rw [mul_comm, mul_smul, sectionRatio_smul, sectionRatio_smul]).symm
  have hc_hom : ∀ d, ∀ a ∈ 𝒜 d, φ₂ a = (c : Γ(X, W)) ^ d * φ₁ a := by
    let _ : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
    let ψ₁ : SymmetricAlgebra R M →ₐ[R] Γ(X, W) :=
      { toRingHom := φ₁
        commutes' := fun r ↦ by
          change X.presheaf.map i₁.op (chartSymRingHom R L v m₁ (algebraMap R _ r)) = _
          rw [chartSymRingHom_algebraMap]
          exact (ConcreteCategory.congr_hom
            ((X.baseRingToStructurePresheaf R).naturality i₁.op) r).symm }
    let ψ₂ : SymmetricAlgebra R M →ₐ[R] Γ(X, W) :=
      { toRingHom := φ₂
        commutes' := fun r ↦ by
          change X.presheaf.map i₂.op (chartSymRingHom R L v m₂ (algebraMap R _ r)) = _
          rw [chartSymRingHom_algebraMap]
          exact (ConcreteCategory.congr_hom
            ((X.baseRingToStructurePresheaf R).naturality i₂.op) r).symm }
    exact fun _ _ ha ↦ AlgHom.apply_eq_pow_mul_of_forall_ι_eq ψ₁ ψ₂ (c : Γ(X, W)) hc_gen ha
  have hu₂₁ : IsUnit (φ₂ (SymmetricAlgebra.ι R M m₁)) := (hc_gen m₁).symm ▸ c.isUnit.mul hu₁
  rw [(Away.lift_eq_of_forall_mem φ₁ φ₂ c hc_hom hm₁ hu₂₁ hu₁).symm]
  exact Proj.SpecMap_awayLift_awayι_eq φ₂ hm₁ Nat.one_pos hm₂ Nat.one_pos hu₂₁ hu₂

end InvertibleSheaf

end UniversalAndCharts

end TauCeti.AlgebraicGeometry

end
