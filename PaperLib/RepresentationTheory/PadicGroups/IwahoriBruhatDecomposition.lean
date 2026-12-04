module

public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.Defs
public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.IwahoriFactorization
public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.IwahoriSubgroup
public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.ExtendedWeyl
public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.AffineInversion
public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.AffineLength
public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.PivotReduction
public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.CosetValuation
public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.CosetDisjoint
public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.PadicWitnesses

/-!
# Iwahori Subgroup, Extended Affine Weyl Group, and the Bruhat–Iwahori Decomposition

This headline textbook module unifies the foundational theory of the Iwahori subgroup
$I_n(F) \le \mathrm{GL}_n(\mathcal{O}_F) \le \mathrm{GL}_n(F)$, the extended affine Weyl group
$\widetilde{W}_n = X_*(T_n) \rtimes S_n$, the affine root hyperplane length function $\ell(w)$,
the disjoint Bruhat–Iwahori double-coset decomposition
$\mathrm{GL}_n(F) = \bigsqcup_{w \in \widetilde{W}_n} I_n(F) \dot{w}_\varpi I_n(F)$, and the
affine Schubert cell equivalence $I_n(F) \dot{w}_\varpi I_n(F) / I_n(F) \simeq k_F^{\ell(w)}$ with
index $[I_n(F) \dot{w}_\varpi I_n(F) : I_n(F)] = q^{\ell(w)}$ across all ranks $n \in \mathbb{N}$:

1. **Bruhat–Iwahori quotient (`IwahoriDoubleCosetQuotient`, `iwahoriBruhatEquiv`,
   `iwahoriBruhatIndex`, `iwahoriBruhatDecomposition`)**: double-coset bijection.
2. **Affine root transvections (`affineRootTransvection`, `monomialGL_conj_affineRootTransvection`,
   `oppSimpleFiniteRootTransvection_mem_doubleCoset`,
   `oppLowestAffineRootTransvection_mem_doubleCoset_of_irreducible`)**: Steinberg reflection law.
3. **Schubert cells (`iwahoriDoubleCosetLeftQuotientEquivFinFun`,
   `iwahoriDoubleCosetLeftQuotient_natCard`)**: $I_n \dot{w}_\varpi I_n / I_n \simeq k_F^{\ell(w)}$.
4. **$p$-Adic witnesses and sharpness (`padicIwahoriBruhatEquiv`,
   `sharpness_borel_mul_iwahori_ne_univ`)**: $\mathbb{Q}_p$ indices and $P_{(0\,1)} \notin B_2 I_2$.

## References

* N. Iwahori and H. Matsumoto (1965), Publ. Math. IHES 25, 5–48, N. Chriss and V. Ginzburg (1997),
  Ch. 7, and D. Bump (1997), §4.6.
-/

@[expose] public section

namespace PadicGroups

open Function Matrix ValuativeRel IsLocalRing
open scoped Pointwise

/-! ### 1. Bruhat–Iwahori Double-Coset Quotient and Canonical Bijection -/

section DoubleCosetQuotient

/-- Equivalence relation on `GL_n(F)` identifying `g₁` and `g₂` when `g₂ ∈ I_n(F) g₁ I_n(F)`. -/
def iwahoriDoubleCosetSetoid (F : Type*) [Field F] [ValuativeRel F] (n : ℕ) :
    Setoid (Matrix.GeneralLinearGroup (Fin n) F) where
  r g₁ g₂ := ∃ h₁ ∈ iwahoriSubgroup F n, ∃ h₂ ∈ iwahoriSubgroup F n, g₂ = h₁ * g₁ * h₂
  iseqv :=
    { refl := fun g ↦
        ⟨1, (iwahoriSubgroup F n).one_mem, 1, (iwahoriSubgroup F n).one_mem, by simp⟩
      symm := by
        rintro g₁ g₂ ⟨h₁, hh₁, h₂, hh₂, rfl⟩
        refine ⟨h₁⁻¹, (iwahoriSubgroup F n).inv_mem hh₁, h₂⁻¹,
          (iwahoriSubgroup F n).inv_mem hh₂, ?_⟩
        group
      trans := by
        rintro g₁ g₂ g₃ ⟨h₁, hh₁, h₂, hh₂, rfl⟩ ⟨k₁, hk₁, k₂, hk₂, rfl⟩
        refine ⟨k₁ * h₁, (iwahoriSubgroup F n).mul_mem hk₁ hh₁,
          h₂ * k₂, (iwahoriSubgroup F n).mul_mem hh₂ hk₂, ?_⟩
        group }

/-- The Bruhat–Iwahori double-coset space `I_n(F) \ GL_n(F) / I_n(F)`. -/
def IwahoriDoubleCosetQuotient (F : Type*) [Field F] [ValuativeRel F] (n : ℕ) : Type _ :=
  Quotient (iwahoriDoubleCosetSetoid F n)

/-- Canonical projection `GL_n(F) → I_n(F) \ GL_n(F) / I_n(F)`. -/
def iwahoriDoubleCosetMk (F : Type*) [Field F] [ValuativeRel F] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) : IwahoriDoubleCosetQuotient F n :=
  Quotient.mk (iwahoriDoubleCosetSetoid F n) g

/-- Two elements of `GL_n(F)` have equal Bruhat–Iwahori double-coset classes if and only if the
second lies in `I_n(F) g₁ I_n(F)`. -/
theorem iwahoriDoubleCosetMk_eq_iff {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) F} :
    iwahoriDoubleCosetMk F g₁ = iwahoriDoubleCosetMk F g₂ ↔
      ∃ h₁ ∈ iwahoriSubgroup F n, ∃ h₂ ∈ iwahoriSubgroup F n, g₂ = h₁ * g₁ * h₂ :=
  Quotient.eq

/-- Agreement between `iwahoriGaussDoubleCoset` (`PivotReduction`) and `iwahoriDoubleCosetSet`
(`CosetValuation`). -/
theorem iwahoriGaussDoubleCoset_eq_iwahoriDoubleCosetSet (F : Type*) [Field F] [ValuativeRel F]
    (ϖ : Fˣ) {n : ℕ} (w : ExtendedAffineWeyl n) :
    iwahoriGaussDoubleCoset F ϖ w = iwahoriDoubleCosetSet F ϖ w :=
  rfl

/-- Over a discrete valuation ring where `ϖ : Fˣ` lifts to an irreducible element `ϖ₀ : 𝒪[F]`,
every `g ∈ GL_n(F)` belongs to `iwahoriDoubleCosetSet F ϖ w` for a unique
`w ∈ ExtendedAffineWeyl n`. -/
theorem iwahoriBruhat_existsUnique_of_irreducible
    {F : Type*} [Field F] [ValuativeRel F] [IsDiscreteValuationRing 𝒪[F]]
    {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) {ϖ : Fˣ} (hϖ : (ϖ₀ : F) = (ϖ : F))
    (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) F) :
    ∃! w : ExtendedAffineWeyl n, g ∈ iwahoriDoubleCosetSet F ϖ w := by
  obtain ⟨w, h₁, h₂, hh₁, hh₂, hfac⟩ :=
    exists_iwahori_bruhat_decomposition_of_irreducible hϖ₀ hϖ n g
  refine ⟨w, ⟨h₁, hh₁, h₂, hh₂, hfac⟩, fun w' hw' ↦ ?_⟩
  rcases hw' with ⟨h₁', hh₁', h₂', hh₂', hfac'⟩
  exact (eq_of_iwahori_mul_monomialGL_mul_iwahori_eq_of_irreducible hϖ₀ hϖ
    hh₁ hh₂ hh₁' hh₂' (hfac.symm.trans hfac')).symm

/-- Canonical Bruhat–Iwahori bijection `W̃_n ≃ I_n(F) \ GL_n(F) / I_n(F)` over a discrete valuation
ring with irreducible uniformizer lift `ϖ₀`. -/
noncomputable def iwahoriBruhatEquivOfIrreducible
    {F : Type*} [Field F] [ValuativeRel F] [IsDiscreteValuationRing 𝒪[F]]
    {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) {ϖ : Fˣ} (hϖ : (ϖ₀ : F) = (ϖ : F)) (n : ℕ) :
    ExtendedAffineWeyl n ≃ IwahoriDoubleCosetQuotient F n := by
  refine Equiv.ofBijective (fun w ↦ iwahoriDoubleCosetMk F (monomialGL ϖ w)) ⟨?_, ?_⟩
  · intro w₁ w₂ heq
    rcases iwahoriDoubleCosetMk_eq_iff.mp heq with ⟨h₁, hh₁, h₂, hh₂, hm⟩
    have hm' :
        (1 : Matrix.GeneralLinearGroup (Fin n) F) * monomialGL ϖ w₂ * 1 =
          h₁ * monomialGL ϖ w₁ * h₂ := by
      simpa using hm
    exact (eq_of_iwahori_mul_monomialGL_mul_iwahori_eq_of_irreducible hϖ₀ hϖ
      (iwahoriSubgroup F n).one_mem (iwahoriSubgroup F n).one_mem hh₁ hh₂ hm').symm
  · intro q
    induction q using Quotient.inductionOn with
    | h g =>
      obtain ⟨w, h₁, h₂, hh₁, hh₂, hfac⟩ :=
        exists_iwahori_bruhat_decomposition_of_irreducible hϖ₀ hϖ n g
      exact ⟨w, iwahoriDoubleCosetMk_eq_iff.mpr ⟨h₁, hh₁, h₂, hh₂, hfac⟩⟩

@[simp]
theorem iwahoriBruhatEquivOfIrreducible_apply
    {F : Type*} [Field F] [ValuativeRel F] [IsDiscreteValuationRing 𝒪[F]]
    {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) {ϖ : Fˣ} (hϖ : (ϖ₀ : F) = (ϖ : F)) (n : ℕ)
    (w : ExtendedAffineWeyl n) :
    iwahoriBruhatEquivOfIrreducible hϖ₀ hϖ n w = iwahoriDoubleCosetMk F (monomialGL ϖ w) :=
  rfl

section LocalFieldBruhat

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- **Unique Bruhat–Iwahori double-coset membership**: for any non-archimedean local field `F` and
uniformizer `ϖ`, every `g ∈ GL_n(F)` belongs to `iwahoriDoubleCosetSet F ϖ w` for a unique
`w ∈ ExtendedAffineWeyl n`. -/
theorem iwahoriBruhat_existsUnique_doubleCoset {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) F) :
    ∃! w : ExtendedAffineWeyl n, g ∈ iwahoriDoubleCosetSet F ϖ w := by
  obtain ⟨ϖ₀, hϖ₀, hϖ_coe⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ
  exact iwahoriBruhat_existsUnique_of_irreducible hϖ₀ hϖ_coe n g

/-- **Canonical Bruhat–Iwahori double-coset equivalence**
`ExtendedAffineWeyl n ≃ IwahoriDoubleCosetQuotient F n` over a non-archimedean local field `F`. -/
noncomputable def iwahoriBruhatEquiv {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (n : ℕ) :
    ExtendedAffineWeyl n ≃ IwahoriDoubleCosetQuotient F n := by
  have hspec :=
    Classical.choose_spec ((TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ)
  exact iwahoriBruhatEquivOfIrreducible hspec.1 hspec.2 n

@[simp]
theorem iwahoriBruhatEquiv_apply {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (n : ℕ)
    (w : ExtendedAffineWeyl n) :
    iwahoriBruhatEquiv F hϖ n w = iwahoriDoubleCosetMk F (monomialGL ϖ w) :=
  rfl

/-- The unique extended affine Weyl element `w ∈ W̃_n` indexing the Bruhat–Iwahori double coset of
`g ∈ GL_n(F)`. -/
noncomputable def iwahoriBruhatIndex {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (n : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin n) F) : ExtendedAffineWeyl n :=
  (iwahoriBruhatEquiv F hϖ n).symm (iwahoriDoubleCosetMk F g)

/-- Every `g ∈ GL_n(F)` belongs to the Bruhat–Iwahori double coset of its `iwahoriBruhatIndex`. -/
theorem mem_iwahoriDoubleCosetSet_iwahoriBruhatIndex {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) F) :
    g ∈ iwahoriDoubleCosetSet F ϖ (iwahoriBruhatIndex F hϖ n g) := by
  have hmk : iwahoriBruhatEquiv F hϖ n (iwahoriBruhatIndex F hϖ n g) =
      iwahoriDoubleCosetMk F g :=
    (iwahoriBruhatEquiv F hϖ n).apply_symm_apply (iwahoriDoubleCosetMk F g)
  rw [iwahoriBruhatEquiv_apply, iwahoriDoubleCosetMk_eq_iff] at hmk
  exact hmk

/-- Characterization of `iwahoriBruhatIndex`: `iwahoriBruhatIndex F hϖ n g = w` iff
`g ∈ iwahoriDoubleCosetSet F ϖ w`. -/
theorem iwahoriBruhatIndex_eq_iff {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) {n : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin n) F} {w : ExtendedAffineWeyl n} :
    iwahoriBruhatIndex F hϖ n g = w ↔ g ∈ iwahoriDoubleCosetSet F ϖ w := by
  constructor
  · rintro rfl
    exact mem_iwahoriDoubleCosetSet_iwahoriBruhatIndex F hϖ n g
  · intro hg
    exact (iwahoriBruhat_existsUnique_doubleCoset F hϖ n g).unique
      (mem_iwahoriDoubleCosetSet_iwahoriBruhatIndex F hϖ n g) hg

@[simp]
theorem iwahoriBruhatIndex_monomialGL {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) {n : ℕ}
    (w : ExtendedAffineWeyl n) :
    iwahoriBruhatIndex F hϖ n (monomialGL ϖ w) = w :=
  (iwahoriBruhatIndex_eq_iff F hϖ).mpr (monomialGL_mem_iwahoriDoubleCosetSet ϖ w)

@[simp]
theorem iwahoriBruhatIndex_one {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (n : ℕ) :
    iwahoriBruhatIndex F hϖ n 1 = 1 := by
  simpa using iwahoriBruhatIndex_monomialGL F hϖ (1 : ExtendedAffineWeyl n)

theorem iwahoriBruhatIndex_eq_one_iff {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) {n : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin n) F} :
    iwahoriBruhatIndex F hϖ n g = 1 ↔ g ∈ iwahoriSubgroup F n := by
  rw [iwahoriBruhatIndex_eq_iff F hϖ, iwahoriDoubleCosetSet_one]
  rfl

@[simp]
theorem iwahoriBruhatIndex_inv {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) :
    iwahoriBruhatIndex F hϖ n g⁻¹ = (iwahoriBruhatIndex F hϖ n g)⁻¹ := by
  rw [iwahoriBruhatIndex_eq_iff F hϖ, iwahoriDoubleCosetSet_inv_mem_iff, inv_inv]
  exact mem_iwahoriDoubleCosetSet_iwahoriBruhatIndex F hϖ n g

theorem iwahoriBruhatIndex_mul_left_of_mem {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) {n : ℕ}
    {h g : Matrix.GeneralLinearGroup (Fin n) F} (hh : h ∈ iwahoriSubgroup F n) :
    iwahoriBruhatIndex F hϖ n (h * g) = iwahoriBruhatIndex F hϖ n g := by
  rw [iwahoriBruhatIndex_eq_iff F hϖ, iwahoriDoubleCosetSet_mul_left_iff ϖ hh]
  exact mem_iwahoriDoubleCosetSet_iwahoriBruhatIndex F hϖ n g

theorem iwahoriBruhatIndex_mul_right_of_mem {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) {n : ℕ}
    {g h : Matrix.GeneralLinearGroup (Fin n) F} (hh : h ∈ iwahoriSubgroup F n) :
    iwahoriBruhatIndex F hϖ n (g * h) = iwahoriBruhatIndex F hϖ n g := by
  rw [iwahoriBruhatIndex_eq_iff F hϖ, iwahoriDoubleCosetSet_mul_right_iff ϖ hh]
  exact mem_iwahoriDoubleCosetSet_iwahoriBruhatIndex F hϖ n g

/-- **Integral Bruhat criterion**: `g ∈ GL_n(𝒪_F)` if and only if the coweight component of its
Bruhat–Iwahori index vanishes (`(iwahoriBruhatIndex F hϖ n g).coweight = 0`). -/
theorem mem_integralGLSubgroup_iff_iwahoriBruhatIndex_coweight_eq_zero
    {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) :
    g ∈ integralGLSubgroup F n ↔ (iwahoriBruhatIndex F hϖ n g).coweight = 0 := by
  have hmon_fin : ∀ σ : Equiv.Perm (Fin n),
      monomialGL ϖ (finiteWeylElem σ) = TauCeti.permutationGL σ := by
    intro σ
    have h1 := monomialGL_coweightElem_mul_finiteWeylElem ϖ (0 : CoweightLattice n) σ
    rw [coweightElem_zero, one_mul] at h1
    have hdiag1 : TauCeti.diagGL (fun i : Fin n ↦ ϖ ^ (0 : CoweightLattice n) i) = 1 := by
      rw [show (fun i : Fin n ↦ ϖ ^ (0 : CoweightLattice n) i) = 1 from
        funext fun _ ↦ zpow_zero ϖ, map_one]
    rw [hdiag1, one_mul] at h1
    exact h1
  constructor
  · intro hg
    obtain ⟨σ, h₁, h₂, hh₁, hh₂, hfac⟩ := exists_iwahori_bruhat_integral F n hg
    have hw : iwahoriBruhatIndex F hϖ n g = finiteWeylElem σ := by
      rw [iwahoriBruhatIndex_eq_iff F hϖ]
      refine ⟨h₁, hh₁, h₂, hh₂, ?_⟩
      rw [hmon_fin]
      exact hfac
    rw [hw]
    rfl
  · intro hcow
    rcases mem_iwahoriDoubleCosetSet_iwahoriBruhatIndex F hϖ n g with ⟨h₁, hh₁, h₂, hh₂, hfac⟩
    set w := iwahoriBruhatIndex F hϖ n g
    have hw_eq : w = finiteWeylElem w.perm := by
      ext i
      · exact congrFun hcow i
      · rfl
    rw [hfac, hw_eq, hmon_fin]
    exact (integralGLSubgroup F n).mul_mem
      ((integralGLSubgroup F n).mul_mem (iwahoriSubgroup_le_integralGLSubgroup F n hh₁)
        (permutationGL_mem_integralGLSubgroup F w.perm))
      (iwahoriSubgroup_le_integralGLSubgroup F n hh₂)

/-- **Master Bruhat–Iwahori Decomposition Theorem**: over any non-archimedean local field `F` with
uniformizer `ϖ`, the Bruhat–Iwahori double cosets `I_n(F) \dot{w}_ϖ I_n(F)` (`w ∈ W̃_n`) are
pairwise disjoint and cover `GL_n(F)`. -/
theorem iwahoriBruhatDecomposition {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (n : ℕ) :
    (⋃ w : ExtendedAffineWeyl n, iwahoriDoubleCosetSet F ϖ (n := n) w) = Set.univ ∧
      Pairwise (Disjoint on iwahoriDoubleCosetSet F ϖ (n := n)) :=
  ⟨iwahoriGauss_iUnion_doubleCoset F hϖ n, pairwiseDisjoint_iwahoriDoubleCosetSet F hϖ⟩

end LocalFieldBruhat

end DoubleCosetQuotient

/-! ### 2. Affine Root Transvections and Steinberg's Reflection Identity -/

section AffineRootTransvections

/-- The elementary root subgroup element `x_{α}(c) = 1 + c ϖ^{α.height} E_{α.row, α.col} ∈ GL_n(F)`
attached to an affine root `α : AffineRoot n`. -/
def affineRootTransvection {F : Type*} [Field F] (ϖ : Fˣ) {n : ℕ} (α : AffineRoot n) (c : F) :
    Matrix.GeneralLinearGroup (Fin n) F :=
  glTransvection α.row α.col α.row_ne_col (c * (ϖ : F) ^ α.height)

@[simp]
theorem affineRootTransvection_zero {F : Type*} [Field F] (ϖ : Fˣ) {n : ℕ} (α : AffineRoot n) :
    affineRootTransvection ϖ α (0 : F) = 1 := by
  simp [affineRootTransvection]

theorem affineRootTransvection_mul {F : Type*} [Field F] (ϖ : Fˣ) {n : ℕ} (α : AffineRoot n)
    (c₁ c₂ : F) :
    affineRootTransvection ϖ α c₁ * affineRootTransvection ϖ α c₂ =
      affineRootTransvection ϖ α (c₁ + c₂) := by
  unfold affineRootTransvection
  rw [glTransvection_mul, add_mul]

@[simp]
theorem affineRootTransvection_inv {F : Type*} [Field F] (ϖ : Fˣ) {n : ℕ} (α : AffineRoot n)
    (c : F) :
    (affineRootTransvection ϖ α c)⁻¹ = affineRootTransvection ϖ α (-c) := by
  unfold affineRootTransvection
  rw [glTransvection_inv, neg_mul]

/-- Exact conjugation covariance of `affineRootTransvection` under `monomialGL ϖ u`:
`u̇_ϖ x_α(c) u̇_ϖ⁻¹ = x_{u · α}(c)`. -/
theorem monomialGL_conj_affineRootTransvection {F : Type*} [Field F] (ϖ : Fˣ) {n : ℕ}
    (u : ExtendedAffineWeyl n) (α : AffineRoot n) (c : F) :
    monomialGL ϖ u * affineRootTransvection ϖ α c * (monomialGL ϖ u)⁻¹ =
      affineRootTransvection ϖ (affineRootAct u α) c := by
  have hϖ_ne : (ϖ : F) ≠ 0 := Units.ne_zero ϖ
  apply Units.ext
  ext i j
  rw [monomialGL_conj_coe_apply]
  unfold affineRootTransvection
  rw [glTransvection_val, glTransvection_val, Matrix.transvection, Matrix.transvection,
    Matrix.add_apply, Matrix.add_apply, Matrix.one_apply, Matrix.one_apply,
    Matrix.single_apply, Matrix.single_apply]
  by_cases hij : i = j
  · subst hij
    have hperm_eq : u.perm⁻¹ i = u.perm⁻¹ i := rfl
    have hnot_α : ¬ (α.row = u.perm⁻¹ i ∧ α.col = u.perm⁻¹ i) := by
      rintro ⟨hr, hc⟩
      exact α.row_ne_col (hr.trans hc.symm)
    have hnot_act : ¬ ((affineRootAct u α).row = i ∧ (affineRootAct u α).col = i) := by
      rintro ⟨hr, hc⟩
      exact (affineRootAct u α).row_ne_col (hr.trans hc.symm)
    simp only [↓reduceIte, hnot_α, hnot_act, add_zero, sub_self, zpow_zero, mul_one]
  · have hperm_ne : u.perm⁻¹ i ≠ u.perm⁻¹ j := u.perm⁻¹.injective.ne hij
    simp only [hij, hperm_ne, ↓reduceIte, zero_add]
    by_cases hpair : i = u.perm α.row ∧ j = u.perm α.col
    · rcases hpair with ⟨rfl, rfl⟩
      have hcan_r : u.perm⁻¹ (u.perm α.row) = α.row := u.perm.symm_apply_apply α.row
      have hcan_c : u.perm⁻¹ (u.perm α.col) = α.col := u.perm.symm_apply_apply α.col
      rw [hcan_r, hcan_c]
      simp only [affineRootAct_row, affineRootAct_col, affineRootAct_height, and_self, ↓reduceIte]
      rw [zpow_sub₀ hϖ_ne, zpow_sub₀ hϖ_ne, zpow_add₀ hϖ_ne]
      ring
    · have hnot_in : ¬ (α.row = u.perm⁻¹ i ∧ α.col = u.perm⁻¹ j) := by
        rintro ⟨hr, hc⟩
        apply hpair
        refine ⟨?_, ?_⟩
        · rw [hr]
          exact (u.perm.apply_symm_apply i).symm
        · rw [hc]
          exact (u.perm.apply_symm_apply j).symm
      have hnot_out : ¬ ((affineRootAct u α).row = i ∧ (affineRootAct u α).col = j) := by
        rintro ⟨hr, hc⟩
        exact hpair ⟨hr.symm, hc.symm⟩
      simp only [hnot_in, hnot_out, ↓reduceIte, mul_zero]

/-- Positive affine root transvections with integral parameter `c₀ : 𝒪[F]` lie in
`iwahoriSubgroup F n`. -/
theorem affineRootTransvection_mem_iwahoriSubgroup_of_irreducible
    {F : Type*} [Field F] [ValuativeRel F] {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀)
    {ϖ : Fˣ} (hϖ : (ϖ₀ : F) = (ϖ : F)) {n : ℕ} {α : AffineRoot n}
    (hα : IsPositiveAffineRoot α) (c₀ : 𝒪[F]) :
    affineRootTransvection ϖ α (c₀ : F) ∈ iwahoriSubgroup F n := by
  have hϖ_max : ϖ₀ ∈ 𝓂[F] := by
    by_contra hnot
    exact hϖ₀.not_isUnit (IsLocalRing.notMem_maximalIdeal.mp hnot)
  unfold affineRootTransvection
  rw [glTransvection_mem_iwahoriSubgroup_iff]
  rcases hα with ⟨hrc, hk0⟩ | ⟨hcr, hk1⟩
  · refine Or.inl ⟨hrc, ?_⟩
    set m : ℕ := α.height.toNat
    have hm : (m : ℤ) = α.height := Int.toNat_of_nonneg hk0
    rw [← hm, zpow_natCast, ← hϖ]
    exact 𝒪[F].mul_mem c₀.2 (𝒪[F].pow_mem ϖ₀.2 m)
  · refine Or.inr ⟨hcr, ?_⟩
    set m : ℕ := (α.height - 1).toNat
    have hm : (m : ℤ) + 1 = α.height := by
      have hnonneg : 0 ≤ α.height - 1 := by omega
      have hcast : (m : ℤ) = α.height - 1 := Int.toNat_of_nonneg hnonneg
      omega
    refine ⟨c₀ * ϖ₀ ^ m * ϖ₀, ?_, Ideal.mul_mem_left 𝓂[F] (c₀ * ϖ₀ ^ m) hϖ_max⟩
    have hpow : (ϖ : F) ^ α.height = (ϖ₀ : F) ^ m * (ϖ₀ : F) := by
      rw [← hm, ← Nat.cast_one, ← Nat.cast_add, zpow_natCast, pow_succ, hϖ]
    rw [hpow, MulMemClass.coe_mul, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    ring

/-- Over a non-archimedean local field, every positive affine root transvection with parameter in
`𝒪[F]` belongs to `iwahoriSubgroup F n`. -/
theorem affineRootTransvection_mem_iwahoriSubgroup
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) {n : ℕ} {α : AffineRoot n}
    (hα : IsPositiveAffineRoot α) (c₀ : 𝒪[F]) :
    affineRootTransvection ϖ α (c₀ : F) ∈ iwahoriSubgroup F n := by
  obtain ⟨ϖ₀, hϖ₀, hϖ_coe⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ
  exact affineRootTransvection_mem_iwahoriSubgroup_of_irreducible hϖ₀ hϖ_coe hα c₀

private lemma simpleReflCosetFiniteUpper_eq_affineRootTransvection
    {F : Type*} [Field F] [ValuativeRel F] (ϖ : Fˣ) {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (x : 𝓀[F]) :
    simpleReflCosetFiniteUpper F i hi x =
      affineRootTransvection ϖ (simpleFiniteRoot i hi) (simpleReflCosetResidueLift F x : F) := by
  apply Units.ext
  ext a b
  rw [coe_simpleReflCosetFiniteUpper]
  simp [affineRootTransvection, glTransvection_val, Matrix.transvection]

private lemma simpleReflCosetAffineLower_eq_affineRootTransvection
    {F : Type*} [Field F] [ValuativeRel F] (ϖ : Fˣ) (n : ℕ) (hn : 2 ≤ n) (x : 𝓀[F]) :
    simpleReflCosetAffineLower F ϖ n hn x =
      affineRootTransvection ϖ (lowestAffineRoot n hn) (simpleReflCosetResidueLift F x : F) := by
  apply Units.ext
  ext a b
  rw [coe_simpleReflCosetAffineLower]
  simp [affineRootTransvection, glTransvection_val, Matrix.transvection]

private lemma simpleFiniteRefl_coweight_eq {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    (simpleFiniteRefl i hi).coweight = 0 :=
  rfl

private lemma simpleFiniteRefl_perm_eq {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    (simpleFiniteRefl i hi).perm = Equiv.swap i ⟨i.val + 1, hi⟩ :=
  rfl

private lemma affineRefl_coweight_eq (n : ℕ) (hn : 2 ≤ n) (k : Fin n) :
    (affineRefl n hn).coweight k =
      if k.val = 0 then -1 else if k.val = n - 1 then 1 else 0 :=
  rfl

private lemma affineRefl_perm_eq (n : ℕ) (hn : 2 ≤ n) :
    (affineRefl n hn).perm = Equiv.swap ⟨0, by omega⟩ ⟨n - 1, by omega⟩ :=
  rfl

private lemma mul_transvection_apply {F : Type*} [Field F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (u v : Fin n) (d : F) (i j : Fin n) :
    (M * Matrix.transvection u v d) i j = M i j + (if j = v then M i u * d else 0) := by
  rw [Matrix.transvection, mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  by_cases hjv : j = v
  · subst hjv
    rw [Finset.sum_eq_single u]
    · simp
    · intro x _ hxu
      have hux : u ≠ x := Ne.symm hxu
      simp [hux]
    · intro hu
      exact absurd (Finset.mem_univ u) hu
  · simp only [hjv, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hvj : v ≠ j := Ne.symm hjv
    simp [hvj]

private lemma steinberg_triple_product_apply {F : Type*} [Field F] {n : ℕ}
    {r c : Fin n} (hrc : r ≠ c) {a b : F} (hab : a * b = 1) :
    (glTransvection r c hrc (-a) * glTransvection c r hrc.symm b *
        glTransvection r c hrc (-a)).1 =
      fun i j ↦
        if i = r then (if j = c then -a else 0)
        else if i = c then (if j = r then b else 0)
        else if i = j then 1 else 0 := by
  ext i j
  change ((Matrix.transvection r c (-a) * Matrix.transvection c r b) *
    Matrix.transvection r c (-a)) i j = _
  rw [mul_transvection_apply, mul_transvection_apply, mul_transvection_apply]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hir : i = r
  · subst hir
    by_cases hjc : j = c
    · subst hjc
      simp only [hrc, hrc.symm, and_self, and_false, ↓reduceIte]
      linear_combination a * hab
    · by_cases hjr : j = i
      · subst hjr
        simp only [hrc, hrc.symm, and_self, and_false, ↓reduceIte]
        linear_combination -hab
      · have hrj : i ≠ j := Ne.symm hjr
        have hcj : c ≠ j := Ne.symm hjc
        simp [hjc, hjr, hrj, hcj]
  · by_cases hic : i = c
    · subst hic
      by_cases hjr : j = r
      · subst hjr
        simp [hrc, hrc.symm]
      · by_cases hjc : j = i
        · subst hjc
          simp only [hrc, hrc.symm, and_self, false_and, ↓reduceIte]
          linear_combination -hab
        · have hcj : i ≠ j := Ne.symm hjc
          simp [hjr, hjc, hcj, hrc, hrc.symm]
    · have hri : r ≠ i := Ne.symm hir
      by_cases hij : i = j
      · subst hij
        have hci : c ≠ i := Ne.symm hic
        simp [hir, hic, hri, hci]
      · simp [hir, hic, hri, hij]

private lemma diagInt_mem_iwahoriSubgroup {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (t₀ : Fin n → 𝒪[F]ˣ) :
    integralGLHom F n (TauCeti.diagGL t₀) ∈ iwahoriSubgroup F n := by
  rw [integralGLHom_mem_iwahoriSubgroup_iff, mem_iwahoriIntSubgroup_iff_entries]
  intro i j hji
  rw [TauCeti.diagGL_apply]
  have hij : i ≠ j := ne_of_gt hji
  simp only [hij, ↓reduceIte]
  exact Ideal.zero_mem _

/-- **Steinberg reflection double-coset membership (finite simple reflection)**: for any unit
`δ₀ ∈ 𝒪[F]ˣ`, the opposite root transvection `x_{-α_i}(δ₀)` belongs to `I_n(F) ṡ_i I_n(F)`. -/
theorem oppSimpleFiniteRootTransvection_mem_doubleCoset
    {F : Type*} [Field F] [ValuativeRel F] (ϖ : Fˣ) {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    {δ₀ : 𝒪[F]} (hδ : IsUnit δ₀) :
    affineRootTransvection ϖ (oppAffineRoot (simpleFiniteRoot i hi)) (δ₀ : F) ∈
      iwahoriDoubleCosetSet F ϖ (simpleFiniteRefl i hi) := by
  let u₀ : 𝒪[F]ˣ := hδ.unit
  have hu₀_val : (u₀ : 𝒪[F]) = δ₀ := IsUnit.unit_spec hδ
  let j₀ : Fin n := ⟨i.val + 1, hi⟩
  have hij : i ≠ j₀ := simpleReflCosetFinite_index_ne i hi
  let a : F := ((u₀⁻¹ : 𝒪[F]ˣ) : 𝒪[F])
  let b : F := (δ₀ : F)
  have hab : a * b = 1 := by
    dsimp [a, b]
    rw [← hu₀_val, ← MulMemClass.coe_mul, Units.inv_mul, OneMemClass.coe_one]
  let x_pos : Matrix.GeneralLinearGroup (Fin n) F := glTransvection i j₀ hij (-a)
  have hx_pos_mem : x_pos ∈ iwahoriSubgroup F n := by
    rw [glTransvection_mem_iwahoriSubgroup_iff]
    refine Or.inl ⟨Nat.lt_succ_self i.val, ?_⟩
    exact 𝒪[F].neg_mem ((u₀⁻¹ : 𝒪[F]ˣ) : 𝒪[F]).2
  let t₀ : Fin n → 𝒪[F]ˣ := fun r ↦ if r = i then -u₀⁻¹ else if r = j₀ then u₀ else 1
  let D : Matrix.GeneralLinearGroup (Fin n) F := integralGLHom F n (TauCeti.diagGL t₀)
  have hD_mem : D ∈ iwahoriSubgroup F n := diagInt_mem_iwahoriSubgroup t₀
  have hopp_eq :
      affineRootTransvection ϖ (oppAffineRoot (simpleFiniteRoot i hi)) (δ₀ : F) =
        glTransvection j₀ i hij.symm b := by
    apply Units.ext
    ext u v
    unfold affineRootTransvection
    simp [b, j₀]
  have hsteinberg :
      x_pos * glTransvection j₀ i hij.symm b * x_pos =
        D * monomialGL ϖ (simpleFiniteRefl i hi) := by
    apply Units.ext
    have hL := steinberg_triple_product_apply hij hab
    change (x_pos * glTransvection j₀ i hij.symm b * x_pos).1 = _
    rw [hL]
    ext r k
    change _ = (D.1 * (monomialGL ϖ (simpleFiniteRefl i hi)).1) r k
    have hD_diag : D.1 = Matrix.diagonal (fun m ↦ ((t₀ m : 𝒪[F]) : F)) := by
      ext u v
      change ((integralGLHom F n (TauCeti.diagGL t₀)).1) u v = _
      rw [integralGLHom_val_apply, TauCeti.diagGL_apply, Matrix.diagonal_apply]
      split_ifs
      · rfl
      · rfl
    rw [hD_diag, Matrix.diagonal_mul, monomialGL_coe_apply]
    simp only [simpleFiniteRefl_coweight_eq, simpleFiniteRefl_perm_eq, Pi.zero_apply, zpow_zero]
    by_cases hri : r = i
    · subst hri
      have ht : ((t₀ r : 𝒪[F]) : F) = -a := by
        simp [t₀, a]
      rw [ht]
      by_cases hkj : k = j₀
      · subst hkj
        dsimp [j₀]
        rw [Equiv.swap_apply_right]
        simp
      · have hswap_ne : r ≠ Equiv.swap r ⟨r.val + 1, hi⟩ k := by
          intro heq
          apply hkj
          have h1 := congrArg (Equiv.swap r ⟨r.val + 1, hi⟩) heq
          dsimp [j₀]
          simpa using h1.symm
        simp only [hswap_ne, ↓reduceIte]
        simp [hkj]
    · by_cases hrj : r = j₀
      · subst hrj
        have ht : ((t₀ j₀ : 𝒪[F]) : F) = b := by
          simp [t₀, hij.symm, b, hu₀_val]
        rw [ht]
        by_cases hki : k = i
        · subst hki
          rw [Equiv.swap_apply_left]
          simp [hij.symm, j₀]
        · have hswap_ne : j₀ ≠ Equiv.swap i ⟨i.val + 1, hi⟩ k := by
            intro heq
            apply hki
            have h1 := congrArg (Equiv.swap i ⟨i.val + 1, hi⟩) heq
            dsimp [j₀] at h1
            simpa using h1.symm
          simp only [hswap_ne, ↓reduceIte, mul_zero]
          simp [hij.symm, hki]
      · have ht : ((t₀ r : 𝒪[F]) : F) = 1 := by
          simp [t₀, hri, hrj]
        rw [ht, one_mul]
        by_cases hrk : r = k
        · subst hrk
          have hrj' : r ≠ ⟨i.val + 1, hi⟩ := hrj
          rw [Equiv.swap_apply_of_ne_of_ne hri hrj']
          simp [hri, hrj]
        · have hswap_ne : r ≠ Equiv.swap i ⟨i.val + 1, hi⟩ k := by
            intro heq
            by_cases hki : k = i
            · subst hki
              rw [Equiv.swap_apply_left] at heq
              exact hrj heq
            · by_cases hkj : k = j₀
              · subst hkj
                dsimp [j₀] at heq
                rw [Equiv.swap_apply_right] at heq
                exact hri heq
              · have hkj' : k ≠ ⟨i.val + 1, hi⟩ := hkj
                rw [Equiv.swap_apply_of_ne_of_ne hki hkj'] at heq
                exact hrk heq
          simp only [hswap_ne, ↓reduceIte]
          simp [hri, hrj, hrk]
  rw [hopp_eq]
  refine ⟨x_pos⁻¹ * D,
    (iwahoriSubgroup F n).mul_mem ((iwahoriSubgroup F n).inv_mem hx_pos_mem) hD_mem,
    x_pos⁻¹, (iwahoriSubgroup F n).inv_mem hx_pos_mem, ?_⟩
  calc
    glTransvection j₀ i hij.symm b
      = x_pos⁻¹ * (x_pos * glTransvection j₀ i hij.symm b * x_pos) * x_pos⁻¹ := by group
    _ = (x_pos⁻¹ * D) * monomialGL ϖ (simpleFiniteRefl i hi) * x_pos⁻¹ := by
        rw [hsteinberg]
        group

/-- **Steinberg reflection double-coset membership (lowest-alcove affine reflection)**: for any
unit `δ₀ ∈ 𝒪[F]ˣ`, the opposite affine root transvection `x_{-α_0}(δ₀)` belongs to
`I_n(F) ṡ_{\mathrm{aff}} I_n(F)`. -/
theorem oppLowestAffineRootTransvection_mem_doubleCoset_of_irreducible
    {F : Type*} [Field F] [ValuativeRel F] {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀)
    {ϖ : Fˣ} (hϖ : (ϖ₀ : F) = (ϖ : F)) (n : ℕ) (hn : 2 ≤ n) {δ₀ : 𝒪[F]} (hδ : IsUnit δ₀) :
    affineRootTransvection ϖ (oppAffineRoot (lowestAffineRoot n hn)) (δ₀ : F) ∈
      iwahoriDoubleCosetSet F ϖ (affineRefl n hn) := by
  have hϖ_ne : (ϖ : F) ≠ 0 := Units.ne_zero ϖ
  let u₀ : 𝒪[F]ˣ := hδ.unit
  have hu₀_val : (u₀ : 𝒪[F]) = δ₀ := IsUnit.unit_spec hδ
  let z0 : Fin n := ⟨0, by omega⟩
  let zn : Fin n := ⟨n - 1, by omega⟩
  have hzn0 : zn ≠ z0 := simpleReflCosetAffine_index_ne n hn
  have hn0v : n - 1 ≠ 0 := by omega
  let a : F := (((u₀⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) * (ϖ : F)
  let b : F := (δ₀ : F) * (ϖ : F)⁻¹
  have hab : a * b = 1 := by
    have hu_mul : (((u₀⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) * (δ₀ : F) = 1 := by
      rw [← hu₀_val, ← MulMemClass.coe_mul, Units.inv_mul, OneMemClass.coe_one]
    calc
      a * b = ((((u₀⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) * (δ₀ : F)) * ((ϖ : F) * (ϖ : F)⁻¹) := by ring
      _ = 1 := by rw [hu_mul, mul_inv_cancel₀ hϖ_ne, mul_one]
  let x_pos : Matrix.GeneralLinearGroup (Fin n) F := glTransvection zn z0 hzn0 (-a)
  have hx_pos_eq :
      x_pos =
        affineRootTransvection ϖ (lowestAffineRoot n hn)
          ((-(u₀⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) := by
    apply Units.ext
    ext r k
    simp [x_pos, a, affineRootTransvection, z0, zn, neg_mul]
  have hx_pos_mem : x_pos ∈ iwahoriSubgroup F n := by
    rw [hx_pos_eq]
    exact affineRootTransvection_mem_iwahoriSubgroup_of_irreducible hϖ₀ hϖ
      (isPositiveAffineRoot_lowestAffineRoot n hn) (-(u₀⁻¹ : 𝒪[F]ˣ))
  let t₀ : Fin n → 𝒪[F]ˣ := fun r ↦ if r = zn then -u₀⁻¹ else if r = z0 then u₀ else 1
  let D : Matrix.GeneralLinearGroup (Fin n) F := integralGLHom F n (TauCeti.diagGL t₀)
  have hD_mem : D ∈ iwahoriSubgroup F n := diagInt_mem_iwahoriSubgroup t₀
  have hopp_eq :
      affineRootTransvection ϖ (oppAffineRoot (lowestAffineRoot n hn)) (δ₀ : F) =
        glTransvection z0 zn hzn0.symm b := by
    apply Units.ext
    ext u v
    unfold affineRootTransvection
    simp [z0, zn, b]
  have hsteinberg :
      x_pos * glTransvection z0 zn hzn0.symm b * x_pos =
        D * monomialGL ϖ (affineRefl n hn) := by
    apply Units.ext
    have hL := steinberg_triple_product_apply hzn0 hab
    change (x_pos * glTransvection z0 zn hzn0.symm b * x_pos).1 = _
    rw [hL]
    ext r k
    change _ = (D.1 * (monomialGL ϖ (affineRefl n hn)).1) r k
    have hD_diag : D.1 = Matrix.diagonal (fun m ↦ ((t₀ m : 𝒪[F]) : F)) := by
      ext u v
      change ((integralGLHom F n (TauCeti.diagGL t₀)).1) u v = _
      rw [integralGLHom_val_apply, TauCeti.diagGL_apply, Matrix.diagonal_apply]
      split_ifs
      · rfl
      · rfl
    rw [hD_diag, Matrix.diagonal_mul, monomialGL_coe_apply]
    by_cases hrzn : r = zn
    · subst hrzn
      have ht : ((t₀ zn : 𝒪[F]) : F) = -(((u₀⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) := by
        simp [t₀]
      rw [ht]
      by_cases hkz0 : k = z0
      · subst hkz0
        have hperm : (affineRefl n hn).perm z0 = zn := by
          rw [affineRefl_perm_eq]
          exact Equiv.swap_apply_left z0 zn
        have hcow : (affineRefl n hn).coweight zn = 1 := by
          rw [affineRefl_coweight_eq n hn zn]
          simp [zn, hn0v]
        rw [hperm, hcow]
        simp [a, neg_mul]
      · have hswap_ne : zn ≠ (affineRefl n hn).perm k := by
          rw [affineRefl_perm_eq]
          intro heq
          apply hkz0
          have h1 := congrArg (Equiv.swap ⟨0, by omega⟩ ⟨n - 1, by omega⟩) heq
          dsimp [z0, zn] at h1 ⊢
          simpa using h1.symm
        simp only [hswap_ne, ↓reduceIte, mul_zero]
        simp [hkz0]
    · by_cases hrz0 : r = z0
      · subst hrz0
        have ht : ((t₀ z0 : 𝒪[F]) : F) = (δ₀ : F) := by
          simp [t₀, hzn0.symm, hu₀_val]
        rw [ht]
        by_cases hkzn : k = zn
        · subst hkzn
          have hperm : (affineRefl n hn).perm zn = z0 := by
            rw [affineRefl_perm_eq]
            exact Equiv.swap_apply_right z0 zn
          have hcow : (affineRefl n hn).coweight z0 = -1 := by
            rw [affineRefl_coweight_eq n hn z0]
            simp [z0]
          rw [hperm, hcow]
          simp [hzn0.symm, b]
        · have hswap_ne : z0 ≠ (affineRefl n hn).perm k := by
            rw [affineRefl_perm_eq]
            intro heq
            apply hkzn
            have h1 := congrArg (Equiv.swap ⟨0, by omega⟩ ⟨n - 1, by omega⟩) heq
            dsimp [z0, zn] at h1 ⊢
            simpa using h1.symm
          simp only [hswap_ne, ↓reduceIte, mul_zero]
          simp [hzn0.symm, hkzn]
      · have ht : ((t₀ r : 𝒪[F]) : F) = 1 := by
          simp [t₀, hrzn, hrz0]
        rw [ht, one_mul]
        have hcow : (affineRefl n hn).coweight r = 0 := by
          rw [affineRefl_coweight_eq n hn r]
          have hr0v : r.val ≠ 0 := fun hv ↦ hrz0 (Fin.ext hv)
          have hrnv : r.val ≠ n - 1 := fun hv ↦ hrzn (Fin.ext hv)
          simp [hr0v, hrnv]
        by_cases hrk : r = k
        · subst hrk
          have hperm : (affineRefl n hn).perm r = r := by
            rw [affineRefl_perm_eq]
            exact Equiv.swap_apply_of_ne_of_ne hrz0 hrzn
          rw [hperm, hcow]
          simp [hrzn, hrz0]
        · have hswap_ne : r ≠ (affineRefl n hn).perm k := by
            rw [affineRefl_perm_eq]
            intro heq
            by_cases hkz0 : k = z0
            · subst hkz0
              rw [Equiv.swap_apply_left] at heq
              exact hrzn heq
            · by_cases hkzn : k = zn
              · subst hkzn
                rw [Equiv.swap_apply_right] at heq
                exact hrz0 heq
              · rw [Equiv.swap_apply_of_ne_of_ne hkz0 hkzn] at heq
                exact hrk heq
          simp only [hswap_ne, ↓reduceIte]
          simp [hrzn, hrz0, hrk]
  rw [hopp_eq]
  refine ⟨x_pos⁻¹ * D,
    (iwahoriSubgroup F n).mul_mem ((iwahoriSubgroup F n).inv_mem hx_pos_mem) hD_mem,
    x_pos⁻¹, (iwahoriSubgroup F n).inv_mem hx_pos_mem, ?_⟩
  calc
    glTransvection z0 zn hzn0.symm b
      = x_pos⁻¹ * (x_pos * glTransvection z0 zn hzn0.symm b * x_pos) * x_pos⁻¹ := by group
    _ = (x_pos⁻¹ * D) * monomialGL ϖ (affineRefl n hn) * x_pos⁻¹ := by
        rw [hsteinberg]
        group

end AffineRootTransvections

/-! ### 3. Single-Step Coset Multiplication, Schubert Cells, and Index $q^{\ell(w)}$ -/

section SchubertCellsAndIndex

/-- Canonical positive affine root `α_s` attached to a simple affine reflection `s`. -/
noncomputable def simpleReflRoot {n : ℕ} {s : ExtendedAffineWeyl n}
    (hs : IsSimpleAffineRefl s) : AffineRoot n :=
  if hfin : ∃ (i : Fin n) (hi : i.val + 1 < n), s = simpleFiniteRefl i hi then
    simpleFiniteRoot hfin.choose hfin.choose_spec.choose
  else
    lowestAffineRoot n (hs.resolve_left hfin).choose

/-- Pointed root-transvection left-coset representative `x_{α_s}(lift x) ∈ I_n(F)` for a simple
affine reflection `s`. -/
noncomputable def simpleReflCosetRep (F : Type*) [Field F] [ValuativeRel F] (ϖ : Fˣ)
    {n : ℕ} {s : ExtendedAffineWeyl n} (hs : IsSimpleAffineRefl s) (x : 𝓀[F]) :
    Matrix.GeneralLinearGroup (Fin n) F :=
  affineRootTransvection ϖ (simpleReflRoot hs) (simpleReflCosetResidueLift F x : F)

/-- Unified root-positivity, single-step length ascent, left-coset representative, and Steinberg
opposite-root specification for any simple affine reflection `s`. -/
theorem simpleReflRoot_spec {F : Type*} [Field F] [ValuativeRel F]
    [IsDiscreteValuationRing 𝒪[F]] {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) {ϖ : Fˣ}
    (hϖ : (ϖ₀ : F) = (ϖ : F)) {n : ℕ} {s : ExtendedAffineWeyl n} (hs : IsSimpleAffineRefl s) :
    let α := simpleReflRoot hs
    IsPositiveAffineRoot α ∧
      affineRootAct s α = oppAffineRoot α ∧
      (∀ w : ExtendedAffineWeyl n,
        iwahoriLength (s * w) = iwahoriLength w + 1 →
          IsPositiveAffineRoot (affineRootAct w⁻¹ α)) ∧
      (∀ x : 𝓀[F], simpleReflCosetRep F ϖ hs x ∈ iwahoriSubgroup F n) ∧
      (∀ g ∈ iwahoriDoubleCosetSet F ϖ s,
        ∃ x : 𝓀[F], ∃ h ∈ iwahoriSubgroup F n,
          g = simpleReflCosetRep F ϖ hs x * monomialGL ϖ s * h) ∧
      (∀ {δ₀ : 𝒪[F]}, IsUnit δ₀ →
        affineRootTransvection ϖ (oppAffineRoot α) (δ₀ : F) ∈ iwahoriDoubleCosetSet F ϖ s) := by
  dsimp only
  by_cases hfin : ∃ (i : Fin n) (hi : i.val + 1 < n), s = simpleFiniteRefl i hi
  · set i := hfin.choose
    set hi := hfin.choose_spec.choose
    have hs_eq : s = simpleFiniteRefl i hi := hfin.choose_spec.choose_spec
    have hroot : simpleReflRoot hs = simpleFiniteRoot i hi := by
      unfold simpleReflRoot
      simp only [hfin, ↓reduceDIte]
      rfl
    have hrep : ∀ x : 𝓀[F], simpleReflCosetRep F ϖ hs x = simpleReflCosetFiniteUpper F i hi x := by
      intro x
      unfold simpleReflCosetRep
      rw [hroot, simpleReflCosetFiniteUpper_eq_affineRootTransvection ϖ i hi x]
    rw [hroot]
    refine ⟨isPositiveAffineRoot_simpleFiniteRoot i hi, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs_eq]
      exact affineRootAct_simpleFiniteRefl_simpleFiniteRoot i hi
    · intro w hlen
      rw [hs_eq] at hlen
      by_contra hneg
      have hdesc := iwahoriLength_simpleFiniteRefl_mul_add_one_of_neg i hi hneg
      omega
    · intro x
      rw [hrep x]
      exact simpleReflCosetFiniteUpper_mem_iwahoriSubgroup F i hi x
    · intro g hg
      rw [hs_eq] at hg
      obtain ⟨x, ⟨h, hh, hgeq⟩, _⟩ := simpleReflCosetFinite_existsUnique F ϖ i hi hg
      refine ⟨x, h, hh, ?_⟩
      rw [hrep x, hs_eq]
      exact hgeq
    · intro δ₀ hδ
      rw [hs_eq]
      exact oppSimpleFiniteRootTransvection_mem_doubleCoset ϖ i hi hδ
  · set hn := (hs.resolve_left hfin).choose
    have hs_eq : s = affineRefl n hn := (hs.resolve_left hfin).choose_spec
    have hroot : simpleReflRoot hs = lowestAffineRoot n hn := by
      unfold simpleReflRoot
      simp only [hfin, ↓reduceDIte]
    have hrep : ∀ x : 𝓀[F],
        simpleReflCosetRep F ϖ hs x = simpleReflCosetAffineLower F ϖ n hn x := by
      intro x
      unfold simpleReflCosetRep
      rw [hroot, simpleReflCosetAffineLower_eq_affineRootTransvection ϖ n hn x]
    rw [hroot]
    refine ⟨isPositiveAffineRoot_lowestAffineRoot n hn, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs_eq]
      exact affineRootAct_affineRefl_lowestAffineRoot n hn
    · intro w hlen
      rw [hs_eq] at hlen
      by_contra hneg
      have hdesc := iwahoriLength_affineRefl_mul_add_one_of_neg n hn hneg
      omega
    · intro x
      rw [hrep x]
      exact simpleReflCosetAffineLower_mem_iwahoriSubgroup_of_irreducible hϖ₀ hϖ n hn x
    · intro g hg
      rw [hs_eq] at hg
      obtain ⟨x, ⟨h, hh, hgeq⟩, _⟩ :=
        simpleReflCosetAffine_existsUnique_of_irreducible hϖ₀ hϖ n hn hg
      refine ⟨x, h, hh, ?_⟩
      rw [hrep x, hs_eq]
      exact hgeq
    · intro δ₀ hδ
      rw [hs_eq]
      exact oppLowestAffineRootTransvection_mem_doubleCoset_of_irreducible hϖ₀ hϖ n hn hδ

/-- Monomial involutivity `(ṡ_ϖ)⁻¹ = ṡ_ϖ` for any simple affine reflection `s`. -/
theorem monomialGL_inv_of_isSimpleAffineRefl {F : Type*} [Field F] (ϖ : Fˣ) {n : ℕ}
    {s : ExtendedAffineWeyl n} (hs : IsSimpleAffineRefl s) :
    (monomialGL ϖ s)⁻¹ = monomialGL ϖ s := by
  apply inv_eq_of_mul_eq_one_right
  rw [← map_mul, mul_self_of_isSimpleAffineRefl hs, map_one]

/-- **Single-step Bruhat–Iwahori double-coset multiplication over a DVR**: whenever `s` is a simple
affine reflection and `iwahoriLength (s * w) = iwahoriLength w + 1`,
`(I_n(F) ṡ_ϖ I_n(F)) * (I_n(F) ẇ_ϖ I_n(F)) = I_n(F) (ṡ_ϖ ẇ_ϖ) I_n(F)`. -/
theorem iwahoriDoubleCosetSet_simple_mul_eq_of_irreducible
    {F : Type*} [Field F] [ValuativeRel F] [IsDiscreteValuationRing 𝒪[F]]
    {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) {ϖ : Fˣ} (hϖ : (ϖ₀ : F) = (ϖ : F))
    {n : ℕ} {s w : ExtendedAffineWeyl n} (hs : IsSimpleAffineRefl s)
    (hlen : iwahoriLength (s * w) = iwahoriLength w + 1) :
    iwahoriDoubleCosetSet F ϖ s * iwahoriDoubleCosetSet F ϖ w =
      iwahoriDoubleCosetSet F ϖ (s * w) := by
  obtain ⟨_, _, hpos_fn, _, hdecomp, _⟩ := simpleReflRoot_spec hϖ₀ hϖ hs
  have hpos : IsPositiveAffineRoot (affineRootAct w⁻¹ (simpleReflRoot hs)) := hpos_fn w hlen
  apply Set.Subset.antisymm
  · rintro g ⟨g₁, ⟨h₁, hh₁, b₁, hb₁, rfl⟩, g₂, ⟨b₂, hb₂, h₂, hh₂, rfl⟩, rfl⟩
    let b : Matrix.GeneralLinearGroup (Fin n) F := b₁ * b₂
    have hb : b ∈ iwahoriSubgroup F n := (iwahoriSubgroup F n).mul_mem hb₁ hb₂
    have hbinv_s : b⁻¹ * monomialGL ϖ s ∈ iwahoriDoubleCosetSet F ϖ s :=
      ⟨b⁻¹, (iwahoriSubgroup F n).inv_mem hb, 1, (iwahoriSubgroup F n).one_mem, by simp⟩
    obtain ⟨x, h₃, hh₃, hb_eq⟩ := hdecomp (b⁻¹ * monomialGL ϖ s) hbinv_s
    have hsb_eq :
        monomialGL ϖ s * b =
          h₃⁻¹ * monomialGL ϖ s * (simpleReflCosetRep F ϖ hs x)⁻¹ := by
      have hinv := congrArg Inv.inv hb_eq
      simp only [_root_.mul_inv_rev, inv_inv, monomialGL_inv_of_isSimpleAffineRefl ϖ hs] at hinv
      rw [hinv, ← mul_assoc]
    let u_right : Matrix.GeneralLinearGroup (Fin n) F :=
      (monomialGL ϖ w)⁻¹ * (simpleReflCosetRep F ϖ hs x)⁻¹ * monomialGL ϖ w
    have hu_right_eq :
        u_right =
          affineRootTransvection ϖ (affineRootAct w⁻¹ (simpleReflRoot hs))
            ((-(simpleReflCosetResidueLift F x) : 𝒪[F]) : F) := by
      dsimp [u_right, simpleReflCosetRep]
      rw [affineRootTransvection_inv, ← map_inv (monomialGL ϖ) w,
        ← inv_inv (monomialGL ϖ w⁻¹), ← NegMemClass.coe_neg]
      have hconj := monomialGL_conj_affineRootTransvection ϖ w⁻¹ (simpleReflRoot hs)
        ((-(simpleReflCosetResidueLift F x) : 𝒪[F]) : F)
      simpa using hconj
    have hu_right_mem : u_right ∈ iwahoriSubgroup F n := by
      rw [hu_right_eq]
      exact affineRootTransvection_mem_iwahoriSubgroup_of_irreducible hϖ₀ hϖ hpos _
    refine ⟨h₁ * h₃⁻¹,
      (iwahoriSubgroup F n).mul_mem hh₁ ((iwahoriSubgroup F n).inv_mem hh₃),
      u_right * h₂,
      (iwahoriSubgroup F n).mul_mem hu_right_mem hh₂, ?_⟩
    dsimp only
    have hassoc_b :
        (h₁ * monomialGL ϖ s * b₁) * (b₂ * monomialGL ϖ w * h₂) =
          h₁ * (monomialGL ϖ s * b) * monomialGL ϖ w * h₂ := by
      dsimp [b]
      group
    rw [hassoc_b, hsb_eq, map_mul]
    dsimp [u_right]
    group
  · rintro g ⟨h₁, hh₁, h₂, hh₂, rfl⟩
    refine ⟨h₁ * monomialGL ϖ s,
      ⟨h₁, hh₁, 1, (iwahoriSubgroup F n).one_mem, by simp⟩,
      monomialGL ϖ w * h₂,
      ⟨1, (iwahoriSubgroup F n).one_mem, h₂, hh₂, by simp⟩, ?_⟩
    dsimp only
    rw [map_mul]
    group

/-- **Single-step left-coset bijection over a DVR**: `(x, g I) ↦ (u_x ṡ_ϖ g) I` defines
`𝓀[F] × (I_n(F) ẇ_ϖ I_n(F) / I_n(F)) ≃ I_n(F) (ṡ_ϖ ẇ_ϖ) I_n(F) / I_n(F)`. -/
noncomputable def iwahoriDoubleCosetLeftQuotientSimpleMulEquivOfIrreducible
    {F : Type*} [Field F] [ValuativeRel F] [IsDiscreteValuationRing 𝒪[F]]
    {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) {ϖ : Fˣ} (hϖ : (ϖ₀ : F) = (ϖ : F))
    {n : ℕ} {s w : ExtendedAffineWeyl n} (hs : IsSimpleAffineRefl s)
    (hlen : iwahoriLength (s * w) = iwahoriLength w + 1) :
    𝓀[F] × iwahoriDoubleCosetLeftQuotient F ϖ w ≃
      iwahoriDoubleCosetLeftQuotient F ϖ (s * w) := by
  obtain ⟨_, hopp_act, _, hrep_mem, hdecomp, hstein⟩ := simpleReflRoot_spec hϖ₀ hϖ hs
  have hmul_dc := iwahoriDoubleCosetSet_simple_mul_eq_of_irreducible hϖ₀ hϖ hs hlen
  let stepQ : 𝓀[F] → (Matrix.GeneralLinearGroup (Fin n) F ⧸ iwahoriSubgroup F n) →
      (Matrix.GeneralLinearGroup (Fin n) F ⧸ iwahoriSubgroup F n) :=
    fun x q ↦ Quotient.liftOn' q
      (fun g ↦ QuotientGroup.mk (simpleReflCosetRep F ϖ hs x * monomialGL ϖ s * g))
      (by
        intro g₁ g₂ hrel
        rw [QuotientGroup.eq]
        have hrel' : g₁⁻¹ * g₂ ∈ iwahoriSubgroup F n :=
          (QuotientGroup.leftRel_apply).mp hrel
        have hcancel :
            (simpleReflCosetRep F ϖ hs x * monomialGL ϖ s * g₁)⁻¹ *
              (simpleReflCosetRep F ϖ hs x * monomialGL ϖ s * g₂) = g₁⁻¹ * g₂ := by group
        rwa [hcancel])
  have hstep_mem :
      ∀ (x : 𝓀[F]) (q : iwahoriDoubleCosetLeftQuotient F ϖ w),
        stepQ x q.1 ∈ iwahoriDoubleCosetLeftQuotient F ϖ (s * w) := by
    rintro x ⟨q, hq⟩
    induction q using QuotientGroup.induction_on with
    | H g =>
      dsimp [stepQ]
      rw [mem_iwahoriDoubleCosetLeftQuotient_mk_iff, ← hmul_dc]
      have hg : g ∈ iwahoriDoubleCosetSet F ϖ w :=
        (mem_iwahoriDoubleCosetLeftQuotient_mk_iff ϖ).mp hq
      exact ⟨simpleReflCosetRep F ϖ hs x * monomialGL ϖ s,
        ⟨simpleReflCosetRep F ϖ hs x, hrep_mem x, 1, (iwahoriSubgroup F n).one_mem, by simp⟩,
        g, hg, rfl⟩
  refine Equiv.ofBijective
    (fun p ↦ ⟨stepQ p.1 p.2.1, hstep_mem p.1 p.2⟩) ⟨?_, ?_⟩
  · rintro ⟨x₁, ⟨q₁, hq₁⟩⟩ ⟨x₂, ⟨q₂, hq₂⟩⟩ heq
    induction q₁ using QuotientGroup.induction_on with
    | H g₁ =>
      induction q₂ using QuotientGroup.induction_on with
      | H g₂ =>
        have hg₁ : g₁ ∈ iwahoriDoubleCosetSet F ϖ w :=
          (mem_iwahoriDoubleCosetLeftQuotient_mk_iff ϖ).mp hq₁
        have hg₂ : g₂ ∈ iwahoriDoubleCosetSet F ϖ w :=
          (mem_iwahoriDoubleCosetLeftQuotient_mk_iff ϖ).mp hq₂
        have hmk_eq :
            QuotientGroup.mk (s := iwahoriSubgroup F n)
                (simpleReflCosetRep F ϖ hs x₁ * monomialGL ϖ s * g₁) =
              QuotientGroup.mk (s := iwahoriSubgroup F n)
                (simpleReflCosetRep F ϖ hs x₂ * monomialGL ϖ s * g₂) :=
          congrArg Subtype.val heq
        have hb_mem :
            (simpleReflCosetRep F ϖ hs x₁ * monomialGL ϖ s * g₁)⁻¹ *
              (simpleReflCosetRep F ϖ hs x₂ * monomialGL ϖ s * g₂) ∈ iwahoriSubgroup F n :=
          QuotientGroup.eq.mp hmk_eq
        set b :=
          (simpleReflCosetRep F ϖ hs x₁ * monomialGL ϖ s * g₁)⁻¹ *
            (simpleReflCosetRep F ϖ hs x₂ * monomialGL ϖ s * g₂)
        have hprod_eq :
            simpleReflCosetRep F ϖ hs x₂ * monomialGL ϖ s * g₂ =
              simpleReflCosetRep F ϖ hs x₁ * monomialGL ϖ s * (g₁ * b) := by
          dsimp [b]
          group
        have hx_eq : x₁ = x₂ := by
          by_contra hx_ne
          let δ₀ : 𝒪[F] :=
            -(simpleReflCosetResidueLift F x₁) + simpleReflCosetResidueLift F x₂
          have hδ_res : IsLocalRing.residue 𝒪[F] δ₀ ≠ 0 := by
            dsimp [δ₀]
            rw [map_add, map_neg, simpleReflCosetResidueLift_residue,
              simpleReflCosetResidueLift_residue]
            intro hz
            exact hx_ne (neg_add_eq_zero.mp hz)
          have hδ_unit : IsUnit δ₀ := by
            rw [← IsLocalRing.notMem_maximalIdeal]
            intro hm
            exact hδ_res ((IsLocalRing.residue_eq_zero_iff δ₀).mpr hm)
          have hconj_opp :
              (monomialGL ϖ s)⁻¹ *
                  ((simpleReflCosetRep F ϖ hs x₁)⁻¹ * simpleReflCosetRep F ϖ hs x₂) *
                  monomialGL ϖ s =
                affineRootTransvection ϖ (oppAffineRoot (simpleReflRoot hs)) (δ₀ : F) := by
            have hsinv := monomialGL_inv_of_isSimpleAffineRefl ϖ hs
            have hrep_diff :
                (simpleReflCosetRep F ϖ hs x₁)⁻¹ * simpleReflCosetRep F ϖ hs x₂ =
                  affineRootTransvection ϖ (simpleReflRoot hs) (δ₀ : F) := by
              dsimp [simpleReflCosetRep, δ₀]
              rw [affineRootTransvection_inv, affineRootTransvection_mul]
            rw [hrep_diff, hsinv]
            have hconj := monomialGL_conj_affineRootTransvection ϖ s
              (simpleReflRoot hs) (δ₀ : F)
            rw [hsinv, hopp_act] at hconj
            exact hconj
          have hg₁b_eq :
              g₁ * b =
                affineRootTransvection ϖ (oppAffineRoot (simpleReflRoot hs)) (δ₀ : F) * g₂ := by
            rw [← hconj_opp]
            calc
              g₁ * b
                = (monomialGL ϖ s)⁻¹ * (simpleReflCosetRep F ϖ hs x₁)⁻¹ *
                    (simpleReflCosetRep F ϖ hs x₁ * monomialGL ϖ s * (g₁ * b)) := by group
              _ = (monomialGL ϖ s)⁻¹ * (simpleReflCosetRep F ϖ hs x₁)⁻¹ *
                    (simpleReflCosetRep F ϖ hs x₂ * monomialGL ϖ s * g₂) := by rw [← hprod_eq]
              _ = ((monomialGL ϖ s)⁻¹ *
                    ((simpleReflCosetRep F ϖ hs x₁)⁻¹ * simpleReflCosetRep F ϖ hs x₂) *
                    monomialGL ϖ s) * g₂ := by group
          have hmem_w : g₁ * b ∈ iwahoriDoubleCosetSet F ϖ w :=
            iwahoriDoubleCosetSet_mul_right_mem ϖ hg₁ hb_mem
          have hmem_sw : g₁ * b ∈ iwahoriDoubleCosetSet F ϖ (s * w) := by
            rw [hg₁b_eq, ← hmul_dc]
            exact ⟨affineRootTransvection ϖ (oppAffineRoot (simpleReflRoot hs)) (δ₀ : F),
              hstein hδ_unit, g₂, hg₂, rfl⟩
          have hw_eq_sw : w = s * w := by
            have hnotdisj :
                ¬ Disjoint (iwahoriDoubleCosetSet F ϖ w) (iwahoriDoubleCosetSet F ϖ (s * w)) :=
              Set.not_disjoint_iff.mpr ⟨g₁ * b, hmem_w, hmem_sw⟩
            exact (disjoint_iwahoriDoubleCosetSet_iff_of_irreducible hϖ₀ hϖ).not_left.mp hnotdisj
          have hlen_contra : iwahoriLength w = iwahoriLength (s * w) :=
            congrArg iwahoriLength hw_eq_sw
          omega
        subst hx_eq
        have hb_simp : b = g₁⁻¹ * g₂ := by
          dsimp [b]
          group
        refine Prod.ext rfl (Subtype.ext ?_)
        rw [QuotientGroup.eq, ← hb_simp]
        exact hb_mem
  · rintro ⟨q, hq⟩
    induction q using QuotientGroup.induction_on with
    | H g =>
      have hg : g ∈ iwahoriDoubleCosetSet F ϖ (s * w) :=
        (mem_iwahoriDoubleCosetLeftQuotient_mk_iff ϖ).mp hq
      rcases hg with ⟨h₁, hh₁, h₂, hh₂, rfl⟩
      have hh₁s : h₁ * monomialGL ϖ s ∈ iwahoriDoubleCosetSet F ϖ s :=
        ⟨h₁, hh₁, 1, (iwahoriSubgroup F n).one_mem, by simp⟩
      obtain ⟨x, h₃, hh₃, hh₁s_eq⟩ := hdecomp (h₁ * monomialGL ϖ s) hh₁s
      let g_w : Matrix.GeneralLinearGroup (Fin n) F := h₃ * monomialGL ϖ w * h₂
      have hg_w : g_w ∈ iwahoriDoubleCosetSet F ϖ w := ⟨h₃, hh₃, h₂, hh₂, rfl⟩
      refine ⟨(x, ⟨QuotientGroup.mk g_w,
        (mem_iwahoriDoubleCosetLeftQuotient_mk_iff ϖ).mpr hg_w⟩), Subtype.ext ?_⟩
      dsimp [stepQ, g_w]
      apply congrArg QuotientGroup.mk
      calc
        simpleReflCosetRep F ϖ hs x * monomialGL ϖ s * (h₃ * monomialGL ϖ w * h₂)
          = (simpleReflCosetRep F ϖ hs x * monomialGL ϖ s * h₃) * monomialGL ϖ w * h₂ := by group
        _ = (h₁ * monomialGL ϖ s) * monomialGL ϖ w * h₂ := by rw [← hh₁s_eq]
        _ = h₁ * monomialGL ϖ (s * w) * h₂ := by
            rw [map_mul]
            group

/-- Right multiplication by `(omegaShift n) ^ r` preserves left-coset spaces of Bruhat–Iwahori
double cosets up to canonical bijection. -/
noncomputable def iwahoriDoubleCosetLeftQuotientMulOmegaShiftZpowEquivOfIrreducible
    {F : Type*} [Field F] [ValuativeRel F] [IsDiscreteValuationRing 𝒪[F]]
    {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) {ϖ : Fˣ} (hϖ : (ϖ₀ : F) = (ϖ : F))
    {n : ℕ} [NeZero n] (w : ExtendedAffineWeyl n) (r : ℤ) :
    iwahoriDoubleCosetLeftQuotient F ϖ w ≃
      iwahoriDoubleCosetLeftQuotient F ϖ (w * (omegaShift n) ^ r) := by
  let Ω : Matrix.GeneralLinearGroup (Fin n) F := monomialGL ϖ ((omegaShift n) ^ r)
  have hnorm : Ω ∈
      Subgroup.normalizer (iwahoriSubgroup F n : Set (Matrix.GeneralLinearGroup (Fin n) F)) := by
    dsimp [Ω]
    rw [map_zpow]
    exact Subgroup.zpow_mem _ (monomialGL_omegaShift_mem_normalizer_of_irreducible hϖ₀ hϖ) r
  have hconj_inv : ∀ b ∈ iwahoriSubgroup F n, Ω⁻¹ * b * Ω ∈ iwahoriSubgroup F n := by
    intro b hb
    have hnorm_inv : Ω⁻¹ ∈
        Subgroup.normalizer (iwahoriSubgroup F n : Set (Matrix.GeneralLinearGroup (Fin n) F)) :=
      (Subgroup.normalizer _).inv_mem hnorm
    have hiff := (Subgroup.mem_normalizer_iff.mp hnorm_inv) b
    simpa using hiff.mp hb
  have hconj_fwd : ∀ b ∈ iwahoriSubgroup F n, Ω * b * Ω⁻¹ ∈ iwahoriSubgroup F n := by
    intro b hb
    exact ((Subgroup.mem_normalizer_iff.mp hnorm) b).mp hb
  let fwdQ : (Matrix.GeneralLinearGroup (Fin n) F ⧸ iwahoriSubgroup F n) →
      (Matrix.GeneralLinearGroup (Fin n) F ⧸ iwahoriSubgroup F n) :=
    fun q ↦ Quotient.liftOn' q (fun g ↦ QuotientGroup.mk (g * Ω))
      (by
        intro g₁ g₂ hrel
        rw [QuotientGroup.eq]
        have hb : g₁⁻¹ * g₂ ∈ iwahoriSubgroup F n := (QuotientGroup.leftRel_apply).mp hrel
        have heq : (g₁ * Ω)⁻¹ * (g₂ * Ω) = Ω⁻¹ * (g₁⁻¹ * g₂) * Ω := by group
        rw [heq]
        exact hconj_inv _ hb)
  have hfwd_mem :
      ∀ q : iwahoriDoubleCosetLeftQuotient F ϖ w,
        fwdQ q.1 ∈ iwahoriDoubleCosetLeftQuotient F ϖ (w * (omegaShift n) ^ r) := by
    rintro ⟨q, hq⟩
    induction q using QuotientGroup.induction_on with
    | H g =>
      dsimp [fwdQ]
      rw [mem_iwahoriDoubleCosetLeftQuotient_mk_iff]
      rcases (mem_iwahoriDoubleCosetLeftQuotient_mk_iff ϖ).mp hq with ⟨h₁, hh₁, h₂, hh₂, rfl⟩
      refine ⟨h₁, hh₁, Ω⁻¹ * h₂ * Ω, hconj_inv h₂ hh₂, ?_⟩
      dsimp [Ω]
      rw [map_mul]
      group
  refine Equiv.ofBijective (fun q ↦ ⟨fwdQ q.1, hfwd_mem q⟩) ⟨?_, ?_⟩
  · rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ heq
    induction q₁ using QuotientGroup.induction_on with
    | H g₁ =>
      induction q₂ using QuotientGroup.induction_on with
      | H g₂ =>
        apply Subtype.ext
        rw [QuotientGroup.eq]
        have hmk :
            QuotientGroup.mk (s := iwahoriSubgroup F n) (g₁ * Ω) =
              QuotientGroup.mk (s := iwahoriSubgroup F n) (g₂ * Ω) :=
          congrArg Subtype.val heq
        have hb : (g₁ * Ω)⁻¹ * (g₂ * Ω) ∈ iwahoriSubgroup F n := QuotientGroup.eq.mp hmk
        have hback := hconj_fwd _ hb
        have hcancel : Ω * ((g₁ * Ω)⁻¹ * (g₂ * Ω)) * Ω⁻¹ = g₁⁻¹ * g₂ := by group
        rwa [hcancel] at hback
  · rintro ⟨q, hq⟩
    induction q using QuotientGroup.induction_on with
    | H g =>
      rcases (mem_iwahoriDoubleCosetLeftQuotient_mk_iff ϖ).mp hq with ⟨h₁, hh₁, h₂, hh₂, rfl⟩
      let g₀ : Matrix.GeneralLinearGroup (Fin n) F :=
        h₁ * monomialGL ϖ w * (Ω * h₂ * Ω⁻¹)
      have hg₀ : g₀ ∈ iwahoriDoubleCosetSet F ϖ w := ⟨h₁, hh₁, Ω * h₂ * Ω⁻¹, hconj_fwd h₂ hh₂, rfl⟩
      refine ⟨⟨QuotientGroup.mk g₀, (mem_iwahoriDoubleCosetLeftQuotient_mk_iff ϖ).mpr hg₀⟩,
        Subtype.ext ?_⟩
      dsimp [fwdQ, g₀, Ω]
      apply congrArg QuotientGroup.mk
      rw [map_mul]
      group

/-- At the identity `1 ∈ W̃_n`, `iwahoriDoubleCosetLeftQuotient F ϖ 1` has a unique element. -/
@[instance_reducible]
noncomputable def uniqueIwahoriDoubleCosetLeftQuotientOne
    (F : Type*) [Field F] [ValuativeRel F] (ϖ : Fˣ) (n : ℕ) :
    Unique (iwahoriDoubleCosetLeftQuotient F ϖ (1 : ExtendedAffineWeyl n)) where
  default :=
    ⟨QuotientGroup.mk 1,
      (mem_iwahoriDoubleCosetLeftQuotient_mk_iff ϖ).mpr
        ⟨1, (iwahoriSubgroup F n).one_mem, 1, (iwahoriSubgroup F n).one_mem, by simp⟩⟩
  uniq := by
    rintro ⟨q, hq⟩
    induction q using QuotientGroup.induction_on with
    | H g =>
      apply Subtype.ext
      change QuotientGroup.mk (s := iwahoriSubgroup F n) g =
        QuotientGroup.mk (s := iwahoriSubgroup F n) 1
      rw [QuotientGroup.eq]
      have hg : g ∈ iwahoriDoubleCosetSet F ϖ (1 : ExtendedAffineWeyl n) :=
        (mem_iwahoriDoubleCosetLeftQuotient_mk_iff ϖ).mp hq
      rw [iwahoriDoubleCosetSet_one] at hg
      simpa using (iwahoriSubgroup F n).inv_mem hg

/-- Recursive affine Schubert coordinate equivalence for elements of prescribed Iwahori–Matsumoto
length `k` over a discrete valuation ring (`n ≥ 1`). -/
noncomputable def iwahoriDoubleCosetSchubertEquivOfLength
    {F : Type*} [Field F] [ValuativeRel F] [IsDiscreteValuationRing 𝒪[F]]
    {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) {ϖ : Fˣ} (hϖ : (ϖ₀ : F) = (ϖ : F))
    {n : ℕ} [NeZero n] :
    ∀ (k : ℕ) (w : ExtendedAffineWeyl n), iwahoriLength w = k →
      iwahoriDoubleCosetLeftQuotient F ϖ w ≃ (Fin k → 𝓀[F])
  | 0, w, hw =>
      let r : ℤ := Classical.choose ((iwahoriLength_eq_zero_iff_exists_omegaShift_zpow w).mp hw)
      have hr : w = 1 * (omegaShift n) ^ r := by
        rw [one_mul]
        exact Classical.choose_spec ((iwahoriLength_eq_zero_iff_exists_omegaShift_zpow w).mp hw)
      let e₁ : iwahoriDoubleCosetLeftQuotient F ϖ w ≃
          iwahoriDoubleCosetLeftQuotient F ϖ (1 * (omegaShift n) ^ r) :=
        { toFun := fun ⟨x, hx⟩ ↦ ⟨x, hr ▸ hx⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨x, hr.symm ▸ hx⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      let e₂ : iwahoriDoubleCosetLeftQuotient F ϖ (1 : ExtendedAffineWeyl n) ≃
          iwahoriDoubleCosetLeftQuotient F ϖ (1 * (omegaShift n) ^ r) :=
        iwahoriDoubleCosetLeftQuotientMulOmegaShiftZpowEquivOfIrreducible hϖ₀ hϖ 1 r
      let u₁ := uniqueIwahoriDoubleCosetLeftQuotientOne F ϖ n
      let e₀ : iwahoriDoubleCosetLeftQuotient F ϖ (1 : ExtendedAffineWeyl n) ≃ (Fin 0 → 𝓀[F]) :=
        { toFun := fun _ ↦ Fin.elim0
          invFun := fun _ ↦ u₁.default
          left_inv := fun x ↦ (u₁.uniq x).symm
          right_inv := fun f ↦ funext fun i ↦ Fin.elim0 i }
      (e₁.trans e₂.symm).trans e₀
  | k + 1, w, hw =>
      have hpos : 0 < iwahoriLength w := by omega
      let s : ExtendedAffineWeyl n :=
        Classical.choose (iwahoriLength_exists_simple_descent_of_pos hpos)
      have hs_spec := Classical.choose_spec (iwahoriLength_exists_simple_descent_of_pos hpos)
      have hs : IsSimpleAffineRefl s := hs_spec.1
      let u : ExtendedAffineWeyl n := s * w
      have hu_len : iwahoriLength u = k := by
        dsimp [u, s]
        omega
      have hsu_eq : s * u = w := by
        dsimp [u]
        rw [← mul_assoc, mul_self_of_isSimpleAffineRefl hs, one_mul]
      have hsu_len : iwahoriLength (s * u) = iwahoriLength u + 1 := by
        rw [hsu_eq, hu_len, hw]
      let e_cast : iwahoriDoubleCosetLeftQuotient F ϖ w ≃
          iwahoriDoubleCosetLeftQuotient F ϖ (s * u) :=
        { toFun := fun ⟨x, hx⟩ ↦ ⟨x, hsu_eq.symm ▸ hx⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨x, hsu_eq ▸ hx⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      let e_step : 𝓀[F] × iwahoriDoubleCosetLeftQuotient F ϖ u ≃
          iwahoriDoubleCosetLeftQuotient F ϖ (s * u) :=
        iwahoriDoubleCosetLeftQuotientSimpleMulEquivOfIrreducible hϖ₀ hϖ hs hsu_len
      let e_rec : iwahoriDoubleCosetLeftQuotient F ϖ u ≃ (Fin k → 𝓀[F]) :=
        iwahoriDoubleCosetSchubertEquivOfLength hϖ₀ hϖ k u hu_len
      (e_cast.trans e_step.symm).trans
        ((Equiv.prodCongr (Equiv.refl 𝓀[F]) e_rec).trans (Fin.consEquiv (fun _ ↦ 𝓀[F])))

/-- **Affine Schubert cell coordinate equivalence over a DVR**:
`I_n(F) ẇ_ϖ I_n(F) / I_n(F) ≃ (Fin (iwahoriLength w) → 𝓀[F])` for all `n : ℕ` and `w ∈ W̃_n`. -/
noncomputable def iwahoriDoubleCosetLeftQuotientEquivFinFunOfIrreducible
    {F : Type*} [Field F] [ValuativeRel F] [IsDiscreteValuationRing 𝒪[F]]
    {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) {ϖ : Fˣ} (hϖ : (ϖ₀ : F) = (ϖ : F))
    {n : ℕ} (w : ExtendedAffineWeyl n) :
    iwahoriDoubleCosetLeftQuotient F ϖ w ≃ (Fin (iwahoriLength w) → 𝓀[F]) :=
  if hn0 : n = 0 then
    have hw_zero : ∀ u : ExtendedAffineWeyl 0, u = 1 := fun u ↦ by
      ext j
      · exact Fin.elim0 j
      · exact Fin.elim0 j
    { toFun := fun _ i ↦ by
        subst hn0
        have hw1 : iwahoriLength w = 0 := by rw [hw_zero w, iwahoriLength_one]
        exact Fin.elim0 (hw1 ▸ i)
      invFun := fun _ ↦
        ⟨QuotientGroup.mk (monomialGL ϖ w),
          monomialGL_mk_mem_iwahoriDoubleCosetLeftQuotient ϖ w⟩
      left_inv := fun q ↦ by
        subst hn0
        have hw1 : w = 1 := hw_zero w
        subst hw1
        let _ : Unique (iwahoriDoubleCosetLeftQuotient F ϖ 1) :=
          uniqueIwahoriDoubleCosetLeftQuotientOne F ϖ 0
        exact Subsingleton.elim _ q
      right_inv := fun f ↦ funext fun i ↦ by
        subst hn0
        have hw1 : iwahoriLength w = 0 := by rw [hw_zero w, iwahoriLength_one]
        exact Fin.elim0 (hw1 ▸ i) }
  else
    let _ : NeZero n := ⟨hn0⟩
    iwahoriDoubleCosetSchubertEquivOfLength hϖ₀ hϖ (iwahoriLength w) w rfl

section LocalFieldSchubert

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- **Single-step Bruhat–Iwahori double-coset multiplication**: when `iwahoriLength (s * w) =
iwahoriLength w + 1`, `(I_n(F) ṡ_ϖ I_n(F)) * (I_n(F) ẇ_ϖ I_n(F)) = I_n(F) (ṡ_ϖ ẇ_ϖ) I_n(F)`. -/
theorem iwahoriDoubleCosetSet_simple_mul_eq {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    {n : ℕ} {s w : ExtendedAffineWeyl n} (hs : IsSimpleAffineRefl s)
    (hlen : iwahoriLength (s * w) = iwahoriLength w + 1) :
    iwahoriDoubleCosetSet F ϖ s * iwahoriDoubleCosetSet F ϖ w =
      iwahoriDoubleCosetSet F ϖ (s * w) := by
  obtain ⟨ϖ₀, hϖ₀, hϖ_coe⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ
  exact iwahoriDoubleCosetSet_simple_mul_eq_of_irreducible hϖ₀ hϖ_coe hs hlen

/-- **Single-step left-coset bijection over a non-archimedean local field**. -/
noncomputable def iwahoriDoubleCosetLeftQuotientSimpleMulEquiv
    {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) {n : ℕ} {s w : ExtendedAffineWeyl n}
    (hs : IsSimpleAffineRefl s) (hlen : iwahoriLength (s * w) = iwahoriLength w + 1) :
    𝓀[F] × iwahoriDoubleCosetLeftQuotient F ϖ w ≃
      iwahoriDoubleCosetLeftQuotient F ϖ (s * w) := by
  have hspec :=
    Classical.choose_spec ((TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ)
  exact iwahoriDoubleCosetLeftQuotientSimpleMulEquivOfIrreducible hspec.1 hspec.2 hs hlen

/-- **Right `ω_n^r`-shift left-coset bijection** over a non-archimedean local field. -/
noncomputable def iwahoriDoubleCosetLeftQuotientMulOmegaShiftZpowEquiv
    {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) {n : ℕ} [NeZero n]
    (w : ExtendedAffineWeyl n) (r : ℤ) :
    iwahoriDoubleCosetLeftQuotient F ϖ w ≃
      iwahoriDoubleCosetLeftQuotient F ϖ (w * (omegaShift n) ^ r) := by
  have hspec :=
    Classical.choose_spec ((TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ)
  exact iwahoriDoubleCosetLeftQuotientMulOmegaShiftZpowEquivOfIrreducible
    hspec.1 hspec.2 w r

/-- **Affine Schubert cell coordinate equivalence** over a non-archimedean local field `F`:
`I_n(F) ẇ_ϖ I_n(F) / I_n(F) ≃ (Fin (iwahoriLength w) → 𝓀[F])`. -/
noncomputable def iwahoriDoubleCosetLeftQuotientEquivFinFun
    {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) {n : ℕ} (w : ExtendedAffineWeyl n) :
    iwahoriDoubleCosetLeftQuotient F ϖ w ≃ (Fin (iwahoriLength w) → 𝓀[F]) := by
  have hspec :=
    Classical.choose_spec ((TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ)
  exact iwahoriDoubleCosetLeftQuotientEquivFinFunOfIrreducible hspec.1 hspec.2 w

/-- Every Bruhat–Iwahori double coset decomposes into finitely many left `I_n(F)`-cosets. -/
theorem iwahoriDoubleCosetLeftQuotient_finite {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    {n : ℕ} (w : ExtendedAffineWeyl n) :
    Finite (iwahoriDoubleCosetLeftQuotient F ϖ w) :=
  Finite.of_equiv (Fin (iwahoriLength w) → 𝓀[F])
    (iwahoriDoubleCosetLeftQuotientEquivFinFun F hϖ w).symm

/-- **General Bruhat–Iwahori double-coset index theorem**: for every `n : ℕ` and `w ∈ W̃_n`,
`Nat.card (iwahoriDoubleCosetLeftQuotient F ϖ w) = (Nat.card 𝓀[F]) ^ (iwahoriLength w)`. -/
theorem iwahoriDoubleCosetLeftQuotient_natCard {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    {n : ℕ} (w : ExtendedAffineWeyl n) :
    Nat.card (iwahoriDoubleCosetLeftQuotient F ϖ w) = (Nat.card 𝓀[F]) ^ (iwahoriLength w) := by
  rw [Nat.card_congr (iwahoriDoubleCosetLeftQuotientEquivFinFun F hϖ w),
    Nat.card_fun, Nat.card_fin]

end LocalFieldSchubert

end SchubertCellsAndIndex

/-! ### 4. Concrete $\mathbb{Q}_p$ Instantiations and Borel–Iwahori Sharpness -/

section ConcretePadicAndSharpness

/-- Canonical Bruhat–Iwahori bijection `W̃_n ≃ I_n(ℚ_p) \ GL_n(ℚ_p) / I_n(ℚ_p)` for any prime `p`
with uniformizer `p ∈ ℚ_pˣ`. -/
noncomputable def padicIwahoriBruhatEquiv (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ) :
    ExtendedAffineWeyl n ≃ IwahoriDoubleCosetQuotient ℚ_[p] n :=
  iwahoriBruhatEquiv ℚ_[p] (isUniformizer_padicUniformizer p) n

/-- Over `ℚ_p`, every Bruhat–Iwahori double coset `I_n(ℚ_p) ẇ_p I_n(ℚ_p)` contains exactly
`p ^ ℓ(w)` left `I_n(ℚ_p)`-cosets. -/
theorem padicIwahoriDoubleCoset_natCard (p : ℕ) [Fact (Nat.Prime p)] {n : ℕ}
    (w : ExtendedAffineWeyl n) :
    Nat.card (iwahoriDoubleCosetLeftQuotient ℚ_[p] (padicUniformizer p) w) =
      p ^ (iwahoriLength w) := by
  rw [iwahoriDoubleCosetLeftQuotient_natCard ℚ_[p] (isUniformizer_padicUniformizer p) w,
    natCard_residueField_padic_eq p]

/-- Closed `p = 2`, `n = 2` witness: in `GL_2(ℚ_2)`, `I_2 (s_1 s_{\mathrm{aff}}) I_2` has `4` left
`I_2(ℚ_2)`-cosets. -/
theorem padicGL2_two_doubleCoset_simple_mul_affine_card :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Nat.card (iwahoriDoubleCosetLeftQuotient ℚ_[2] (padicUniformizer 2)
      (simpleFiniteRefl (0 : Fin 2) (by decide) * affineRefl 2 (by decide))) = 4 := by
  dsimp only
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicIwahoriDoubleCoset_natCard 2, padicWeyl2_iwahoriLength_simple_mul_affine]
  rfl

/-- Closed `p = 3`, `n = 3` witness: in `GL_3(ℚ_3)`, `I_3 t_{(2,1,0)} I_3` has `81` left
`I_3(ℚ_3)`-cosets. -/
theorem padicGL3_three_doubleCoset_staircase_card :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    Nat.card (iwahoriDoubleCosetLeftQuotient ℚ_[3] (padicUniformizer 3)
      (coweightElem ![2, 1, 0])) = 81 := by
  dsimp only
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [padicIwahoriDoubleCoset_natCard 3, padicWeyl3_iwahoriLength_dominantStaircase.2.1]
  rfl

/-- **Sharpness of Weyl-indexed Iwahori–Iwasawa decomposition**: in `GL_2(F)` over any discretely
valued field `F`, the swap matrix `P_{(0 1)}` does NOT lie in the naive product
`B_2(F) · I_2(F)` (whereas `GL_2(F) = ⋃_{σ ∈ S_2} B_2(F) P_σ I_2(F)` holds by
`iwahori_iwasawa_bruhat_decomposition_of_dvr`). -/
theorem sharpness_borel_mul_iwahori_ne_univ (F : Type*) [Field F] [ValuativeRel F] :
    TauCeti.permutationGL (k := F) (Equiv.swap (0 : Fin 2) 1) ∉
      (TauCeti.upperTriangularGroup (Fin 2) F : Set (Matrix.GeneralLinearGroup (Fin 2) F)) *
        (iwahoriSubgroup F 2 : Set (Matrix.GeneralLinearGroup (Fin 2) F)) := by
  rintro ⟨b, hb, h, hh, heq⟩
  have hb10 : b.1 1 0 = 0 :=
    (TauCeti.UpperTriangularGroup.mem_iff.mp hb) (by decide : (0 : Fin 2) < 1)
  have hb11_ne : b.1 1 1 ≠ 0 := by
    intro hb11
    have hmul_inv : (b.1 * (b⁻¹).1) 1 1 = (1 : Matrix (Fin 2) (Fin 2) F) 1 1 :=
      congrFun (congrFun b.val_inv 1) 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, hb10, hb11, zero_mul, zero_mul, add_zero,
      Matrix.one_apply_eq] at hmul_inv
    exact zero_ne_one hmul_inv
  rcases hh with ⟨h₀, hh₀, rfl⟩
  have hh11_unit : IsUnit (h₀.1 1 1) := iwahoriInt_isUnit_diag F hh₀ 1
  have hentry11 :
      (b * integralGLHom F 2 h₀).1 1 1 =
        (TauCeti.permutationGL (k := F) (Equiv.swap (0 : Fin 2) 1)).1 1 1 :=
    congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) F ↦ g.1 1 1) heq
  have hswap_eq :
      TauCeti.permutationGL (k := F) (Equiv.swap (0 : Fin 2) 1) =
        monomialGL (1 : Fˣ) (finiteWeylElem (Equiv.swap (0 : Fin 2) 1)) := by
    have h1 :=
      monomialGL_coweightElem_mul_finiteWeylElem (1 : Fˣ) (0 : CoweightLattice 2)
        (Equiv.swap (0 : Fin 2) 1)
    rw [coweightElem_zero, one_mul] at h1
    have hdiag1 : TauCeti.diagGL (fun i : Fin 2 ↦ (1 : Fˣ) ^ (0 : CoweightLattice 2) i) = 1 := by
      rw [show (fun i : Fin 2 ↦ (1 : Fˣ) ^ (0 : CoweightLattice 2) i) = 1 from
        funext fun _ ↦ zpow_zero 1, map_one]
    rw [hdiag1, one_mul] at h1
    exact h1.symm
  have hswap11 : (TauCeti.permutationGL (k := F) (Equiv.swap (0 : Fin 2) 1)).1 1 1 = 0 := by
    rw [hswap_eq, monomialGL_coe_apply]
    simp [finiteWeylElem_perm]
  rw [hswap11, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hb10, zero_mul, zero_add]
    at hentry11
  have hh11_zero : ((h₀.1 1 1 : 𝒪[F]) : F) = 0 :=
    (mul_eq_zero.mp hentry11).resolve_left hb11_ne
  exact hh11_unit.ne_zero (Subtype.ext hh11_zero)

end ConcretePadicAndSharpness

end PadicGroups
