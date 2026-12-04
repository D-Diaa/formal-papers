module

public import PaperLib.Geometry.Metric.GromovHausdorffCloud.Basic
public import PaperLib.Topology.MetricSpace.DoubleGluedSpace
public import PaperLib.Topology.MetricSpace.EuclideanDistortion.HilbertDistortion
public import PaperLib.Topology.MetricSpace.LipschitzDistortion
public import PaperLib.Topology.Algebra.OrbitSpaceCompact.OrbitalMetric
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Orbital Pseudometrics and Hilbertian Bi-Lipschitz Distortion of Orbit Quotients

This module develops the functorial metric geometry of isometric group-action orbit spaces
`MulAction.orbitRel.Quotient G X` equipped with the orbital pseudometric
`PaperLib.MulAction.orbitDist G` and computes their Hilbertian bi-Lipschitz distortion
`Metric.hilbertDistortion` under standard Lean axioms:

1. **Symmetric orbital distance characterization** (`MulAction.orbitDist_mk_eq_sInf_orbit_pair`,
   `MulAction.orbitDist_mk_le_dist_of_mem_orbit`): equivalence of the one-sided infimum
   $\inf_{g \in G} \mathrm{dist}(g \cdot x, y)$ with the symmetric Hausdorff-style infimum
   $\inf \{\mathrm{dist}(p, q) \mid p \in G \cdot x,\; q \in G \cdot y\}$.
2. **Equivariant isometry equivalence** (`MulAction.orbitQuotientIsometryEquiv`,
   `Metric.hilbertDistortion_orbitRelQuotient_eq_of_equivariant`): an equivariant isometric
   equivalence `(φ : G ≃* H)`, `(e : X ≃ᵢ Y)` induces an isometric equivalence
   `orbitRel.Quotient G X ≃ᵢ orbitRel.Quotient H Y` and preserves `Metric.hilbertDistortion`.
3. **Submetric-equivariant isometric descent** (`MulAction.isometry_orbitDescend_of_submetric`,
   `Metric.hilbertDistortion_orbitRelQuotient_le_of_submetric`): if `φ : H →* G` and an isometric
   embedding `ι : S → X` are equivariant and every `G`-translate distance between images in `X`
   is dominated by an `H`-translate distance in `S`, then `Metric.orbitDescend` descends to an
   isometric embedding `orbitRel.Quotient H S → orbitRel.Quotient G X` and
   `hilbertDistortion (orbitRel.Quotient H S) ≤ hilbertDistortion (orbitRel.Quotient G X)`.
4. **Product with a trivial action** (`MulAction.orbitQuotientProdTrivialIsometryEquiv`,
   `Metric.hilbertDistortion_orbitRelQuotient_prodL2_trivial`): for `G` acting trivially on the
   second factor of `Metric.ProdL2 X Y`, `orbitRel.Quotient G (Metric.ProdL2 X Y)` is isometrically
   equivalent to `Metric.ProdL2 (orbitRel.Quotient G X) Y`, so its Hilbertian distortion equals
   `max (hilbertDistortion (orbitRel.Quotient G X)) (hilbertDistortion Y)`.
5. **Normal-subgroup iterated orbit quotients**
   (`MulAction.orbitQuotientNormalQuotientIsometryEquiv`,
   `Metric.hilbertDistortion_orbitRelQuotient_quotientGroup`): for a normal subgroup `N` of `G`,
   the quotient group `G ⧸ N` acts by isometries on `orbitRel.Quotient N X` with orbit space
   isometrically equivalent to `orbitRel.Quotient G X`, preserving `Metric.hilbertDistortion`.
6. **Concrete evaluations** (`MulAction.orbitQuotientTrivialIsometryEquiv`,
   `Metric.hilbertDistortion_orbitRelQuotient_trivial`,
   `Metric.hilbertDistortion_orbitRelQuotient_doubleGluedSpace`,
   `Metric.hilbertDistortion_orbitRelQuotient_units_int_real`): trivial actions and double-glued
   sheet exchanges preserve Hilbertian distortion, and the sign-orbit space $\mathbb{R} /
   \mathbb{Z}^\times$ embeds isometrically into $\mathbb{R}$ with distortion `1`.

## Source correspondence

- `\label{sec:orbit-distortion}`: `MulAction.orbitDist_mk_eq_sInf_orbit_pair`,
  `MulAction.orbitQuotientIsometryEquiv`, `MulAction.isometry_orbitDescend_of_submetric`,
  `MulAction.orbitQuotientProdTrivialIsometryEquiv`,
  `MulAction.orbitQuotientNormalQuotientIsometryEquiv`,
  `Metric.hilbertDistortion_orbitRelQuotient_units_int_real`.
- `\label{prop:orbit-distortion-symm}`: `MulAction.orbitDist_mk_eq_sInf_orbit_pair`,
  `MulAction.orbitDist_mk_le_dist_of_mem_orbit`.
- `\label{thm:orbit-distortion-equivariant}`: `MulAction.orbitQuotientIsometryEquiv`,
  `MulAction.orbitQuotientIsometryEquiv_def`, `MulAction.orbitQuotientIsometryEquiv_apply`,
  `MulAction.orbitQuotientIsometryEquiv_symm_apply`,
  `Metric.hilbertDistortion_orbitRelQuotient_eq_of_equivariant`.
- `\label{thm:orbit-distortion-submetric}`: `MulAction.isometry_orbitDescend_of_submetric`,
  `Metric.hilbertDistortion_orbitRelQuotient_le_of_submetric`.
- `\label{thm:orbit-distortion-prodL2}`: `MulAction.instSMulProdL2Trivial`,
  `MulAction.smul_prodL2_fst`, `MulAction.smul_prodL2_snd`, `MulAction.smul_prodL2_mk`,
  `MulAction.instMulActionProdL2Trivial`, `MulAction.instIsIsometricSMulProdL2Trivial`,
  `MulAction.orbitQuotientProdTrivialIsometryEquiv`,
  `MulAction.orbitQuotientProdTrivialIsometryEquiv_def`,
  `MulAction.orbitQuotientProdTrivialIsometryEquiv_mk`,
  `MulAction.orbitQuotientProdTrivialIsometryEquiv_symm_mk`,
  `Metric.hilbertDistortion_orbitRelQuotient_prodL2_trivial`.
- `\label{thm:orbit-distortion-quotient-group}`: `MulAction.instIsIsometricSMulSubgroup`,
  `MulAction.instIsIsometricSMulQuotientGroup`,
  `MulAction.orbitQuotientNormalQuotientIsometryEquiv`,
  `MulAction.orbitQuotientNormalQuotientIsometryEquiv_def`,
  `MulAction.orbitQuotientNormalQuotientIsometryEquiv_mk_mk`,
  `MulAction.orbitQuotientNormalQuotientIsometryEquiv_symm_mk`,
  `Metric.hilbertDistortion_orbitRelQuotient_quotientGroup`.
- `\label{prop:orbit-distortion-witnesses}`: `MulAction.orbitQuotientTrivialIsometryEquiv`,
  `MulAction.orbitQuotientTrivialIsometryEquiv_def`,
  `MulAction.orbitQuotientTrivialIsometryEquiv_apply`,
  `MulAction.orbitQuotientTrivialIsometryEquiv_symm_apply`,
  `Metric.hilbertDistortion_orbitRelQuotient_trivial`,
  `Metric.hilbertDistortion_orbitRelQuotient_doubleGluedSpace`,
  `Metric.hilbertDistortion_orbitRelQuotient_units_int_real`.
-/

public section

open Filter Function Set
open scoped ENNReal Metric NNReal

namespace MulAction

open PaperLib.MulAction

/-! ### Symmetric Orbital Distance Characterization -/

section SymmetricOrbitDist

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

/-- Symmetric characterization of `PaperLib.MulAction.orbitDist`: for any isometric group action of
`G` on a pseudometric space `X`, the orbital distance between `[x]` and `[y]` equals the infimum of
`dist p q` over all pairs `(p, q)` with `p ∈ orbit G x` and `q ∈ orbit G y`. -/
theorem orbitDist_mk_eq_sInf_orbit_pair (x y : X) :
    orbitDist G (Quotient.mk (orbitRel G X) x) (Quotient.mk (orbitRel G X) y) =
      sInf {r : ℝ | ∃ p ∈ orbit G x, ∃ q ∈ orbit G y, r = dist p q} := by
  have hset :
      {r : ℝ | ∃ p ∈ orbit G x, ∃ q ∈ orbit G y, r = dist p q} =
        Set.range fun g : G ↦ dist (g • x) y := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_range, mem_orbit_iff]
    constructor
    · rintro ⟨p, ⟨a, rfl⟩, q, ⟨b, rfl⟩, rfl⟩
      refine ⟨b⁻¹ * a, ?_⟩
      rw [mul_smul, ← dist_smul b, smul_inv_smul]
    · rintro ⟨g, rfl⟩
      exact ⟨g • x, ⟨g, rfl⟩, y, ⟨1, one_smul G y⟩, rfl⟩
  rw [orbitDist_mk, hset]

/-- For any `p ∈ orbit G x` and `q ∈ orbit G y`, the orbital distance between `[x]` and `[y]` is
bounded above by `dist p q`. -/
theorem orbitDist_mk_le_dist_of_mem_orbit {x y p q : X}
    (hp : p ∈ orbit G x) (hq : q ∈ orbit G y) :
    orbitDist G (Quotient.mk (orbitRel G X) x) (Quotient.mk (orbitRel G X) y) ≤ dist p q := by
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, rfl⟩ := hq
  calc
    orbitDist G (Quotient.mk (orbitRel G X) x) (Quotient.mk (orbitRel G X) y)
      ≤ dist ((b⁻¹ * a) • x) y := orbitDist_mk_le_dist_smul (b⁻¹ * a) x y
    _ = dist (a • x) (b • y) := by rw [mul_smul, ← dist_smul b, smul_inv_smul]

end SymmetricOrbitDist

/-! ### Equivariant Isometry Equivalence of Orbit Spaces -/

section EquivariantIsometry

variable {G X H Y : Type*}
  [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  [Group H] [PseudoMetricSpace Y] [MulAction H Y] [IsIsometricSMul H Y]

/-- An equivariant isometric equivalence `(φ : G ≃* H)`, `(e : X ≃ᵢ Y)` induces an isometric
equivalence between the orbital pseudometric spaces `orbitRel.Quotient G X` and
`orbitRel.Quotient H Y`. -/
@[expose]
def orbitQuotientIsometryEquiv (φ : G ≃* H) (e : X ≃ᵢ Y)
    (he : ∀ (g : G) (x : X), e (g • x) = φ g • e x) :
    orbitRel.Quotient G X ≃ᵢ orbitRel.Quotient H Y where
  toEquiv := TauCeti.MulAction.orbitRelQuotientCongr φ e.toEquiv he
  isometry_toFun := Isometry.of_dist_eq fun q₁ q₂ ↦ by
    refine Quotient.inductionOn₂ q₁ q₂ fun x₁ x₂ ↦ ?_
    simp only [Equiv.toFun_as_coe, TauCeti.MulAction.orbitRelQuotientCongr_mk]
    change orbitDist H (Quotient.mk (orbitRel H Y) (e x₁)) (Quotient.mk (orbitRel H Y) (e x₂)) =
      orbitDist G (Quotient.mk (orbitRel G X) x₁) (Quotient.mk (orbitRel G X) x₂)
    rw [orbitDist_mk, orbitDist_mk]
    have hfun : (fun g : G ↦ dist (φ g • e x₁) (e x₂)) = fun g : G ↦ dist (g • x₁) x₂ := by
      ext g
      rw [← he g x₁, e.dist_eq]
    rw [← φ.surjective.range_comp, Function.comp_def, hfun]

/-- Definitional unfolding of `MulAction.orbitQuotientIsometryEquiv`. -/
theorem orbitQuotientIsometryEquiv_def (φ : G ≃* H) (e : X ≃ᵢ Y)
    (he : ∀ (g : G) (x : X), e (g • x) = φ g • e x) :
    (orbitQuotientIsometryEquiv φ e he).toEquiv =
      TauCeti.MulAction.orbitRelQuotientCongr φ e.toEquiv he := rfl

/-- Evaluation of `MulAction.orbitQuotientIsometryEquiv` on an orbit class. -/
@[simp]
theorem orbitQuotientIsometryEquiv_apply (φ : G ≃* H) (e : X ≃ᵢ Y)
    (he : ∀ (g : G) (x : X), e (g • x) = φ g • e x) (x : X) :
    orbitQuotientIsometryEquiv φ e he (Quotient.mk (orbitRel G X) x) =
      Quotient.mk (orbitRel H Y) (e x) :=
  TauCeti.MulAction.orbitRelQuotientCongr_mk φ e.toEquiv he x

/-- Evaluation of the inverse of `MulAction.orbitQuotientIsometryEquiv` on an orbit class. -/
@[simp]
theorem orbitQuotientIsometryEquiv_symm_apply (φ : G ≃* H) (e : X ≃ᵢ Y)
    (he : ∀ (g : G) (x : X), e (g • x) = φ g • e x) (y : Y) :
    (orbitQuotientIsometryEquiv φ e he).symm (Quotient.mk (orbitRel H Y) y) =
      Quotient.mk (orbitRel G X) (e.symm y) :=
  TauCeti.MulAction.orbitRelQuotientCongr_symm_mk φ e.toEquiv he y

end EquivariantIsometry

/-! ### Submetric-Equivariant Isometric Descent -/

section SubmetricDescent

/-- **Submetric-equivariant isometric descent**: if `φ : H →* G` and an isometric embedding
`ι : S → X` are equivariant (`ι (h • s) = φ h • ι s`) and every `G`-translate distance between
images in `X` is dominated by an `H`-translate distance in `S`, then the descended map
`orbitRel.Quotient H S → orbitRel.Quotient G X` is an isometric embedding. -/
theorem isometry_orbitDescend_of_submetric
    {H S G X : Type*} [Group H] [PseudoMetricSpace S] [MulAction H S] [IsIsometricSMul H S]
    [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
    {φ : H →* G} {ι : S → X} (hι : Isometry ι)
    (heq : ∀ (h : H) (s : S), ι (h • s) = φ h • ι s)
    (hsub : ∀ (s₁ s₂ : S) (g : G), ∃ h : H, dist (h • s₁) s₂ ≤ dist (g • ι s₁) (ι s₂)) :
    Isometry (Metric.orbitDescend (G := H) (fun s : S ↦ Quotient.mk (orbitRel G X) (ι s))
      fun h s ↦ by rw [heq h s]; exact Quotient.sound (s := orbitRel G X) ⟨φ h, rfl⟩) := by
  refine Isometry.of_dist_eq fun q₁ q₂ ↦ ?_
  refine Quotient.inductionOn₂ q₁ q₂ fun s₁ s₂ ↦ ?_
  rw [Metric.orbitDescend_mk, Metric.orbitDescend_mk]
  change orbitDist G (Quotient.mk (orbitRel G X) (ι s₁)) (Quotient.mk (orbitRel G X) (ι s₂)) =
    orbitDist H (Quotient.mk (orbitRel H S) s₁) (Quotient.mk (orbitRel H S) s₂)
  refine le_antisymm ?_ ?_
  · rw [orbitDist_mk]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨h, rfl⟩
    calc
      orbitDist G (Quotient.mk (orbitRel G X) (ι s₁)) (Quotient.mk (orbitRel G X) (ι s₂))
        ≤ dist (φ h • ι s₁) (ι s₂) := orbitDist_mk_le_dist_smul (φ h) (ι s₁) (ι s₂)
      _ = dist (ι (h • s₁)) (ι s₂) := by rw [← heq h s₁]
      _ = dist (h • s₁) s₂ := hι.dist_eq (h • s₁) s₂
  · rw [orbitDist_mk]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨g, rfl⟩
    obtain ⟨h, hh⟩ := hsub s₁ s₂ g
    exact (orbitDist_mk_le_dist_smul h s₁ s₂).trans hh

end SubmetricDescent

/-! ### Product with a Trivial Action -/

section ProdL2Trivial

/-- Scoped scalar action of `G` on `Metric.ProdL2 X Y` acting on the first coordinate and
trivially on the second coordinate. -/
scoped instance instSMulProdL2Trivial {G X Y : Type*} [SMul G X] : SMul G (Metric.ProdL2 X Y) where
  smul g p := ⟨g • p.fst, p.snd⟩

/-- First coordinate of the product-with-trivial action on `Metric.ProdL2 X Y`. -/
@[simp]
theorem smul_prodL2_fst {G X Y : Type*} [SMul G X] (g : G) (p : Metric.ProdL2 X Y) :
    (g • p).fst = g • p.fst := rfl

/-- Second coordinate of the product-with-trivial action on `Metric.ProdL2 X Y`. -/
@[simp]
theorem smul_prodL2_snd {G X Y : Type*} [SMul G X] (g : G) (p : Metric.ProdL2 X Y) :
    (g • p).snd = p.snd := rfl

/-- Action of `G` on a pair `⟨x, y⟩ : Metric.ProdL2 X Y`. -/
@[simp]
theorem smul_prodL2_mk {G X Y : Type*} [SMul G X] (g : G) (x : X) (y : Y) :
    g • (⟨x, y⟩ : Metric.ProdL2 X Y) = ⟨g • x, y⟩ := rfl

/-- Scoped `MulAction` of `G` on `Metric.ProdL2 X Y` acting trivially on the second factor. -/
scoped instance instMulActionProdL2Trivial {G X Y : Type*} [Monoid G] [MulAction G X] :
    MulAction G (Metric.ProdL2 X Y) where
  one_smul p := by
    cases p
    simp only [smul_prodL2_mk, one_smul]
  mul_smul g₁ g₂ p := by
    cases p
    simp only [smul_prodL2_mk, mul_smul]

/-- Scoped `IsIsometricSMul` of `G` on `Metric.ProdL2 X Y` when `G` acts by isometries on `X`
and trivially on `Y`. -/
scoped instance instIsIsometricSMulProdL2Trivial {G X Y : Type*}
    [Monoid G] [PseudoMetricSpace X] [PseudoMetricSpace Y] [MulAction G X] [IsIsometricSMul G X] :
    IsIsometricSMul G (Metric.ProdL2 X Y) where
  isometry_smul g := Isometry.of_dist_eq fun p q ↦ by
    simp only [Metric.ProdL2.dist_eq, smul_prodL2_fst, smul_prodL2_snd, dist_smul]

private lemma orbitDist_prodL2_mk {G X Y : Type*}
    [Group G] [PseudoMetricSpace X] [PseudoMetricSpace Y] [MulAction G X] [IsIsometricSMul G X]
    (p q : Metric.ProdL2 X Y) :
    orbitDist G (Quotient.mk (orbitRel G (Metric.ProdL2 X Y)) p)
        (Quotient.mk (orbitRel G (Metric.ProdL2 X Y)) q) =
      Real.sqrt
        (orbitDist G (Quotient.mk (orbitRel G X) p.fst) (Quotient.mk (orbitRel G X) q.fst) ^ 2 +
          dist p.snd q.snd ^ 2) := by
  rw [orbitDist_mk]
  set a : ℝ := orbitDist G (Quotient.mk (orbitRel G X) p.fst) (Quotient.mk (orbitRel G X) q.fst)
  set b : ℝ := dist p.snd q.snd
  set R : ℝ := sInf (Set.range fun g : G ↦ dist (g • p) q)
  have ha0 : 0 ≤ a := orbitDist_nonneg _ _
  have hb0 : 0 ≤ b := dist_nonneg
  have hR0 : 0 ≤ R := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨_, rfl⟩
    exact dist_nonneg
  refine le_antisymm ?_ ?_
  · have hbR : b ≤ R := by
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨g, rfl⟩
      calc
        b = dist (g • p).snd q.snd := by simp [b]
        _ ≤ max (dist (g • p).fst q.fst) (dist (g • p).snd q.snd) := le_max_right _ _
        _ ≤ dist (g • p) q := Metric.ProdL2.max_dist_le_dist _ _
    rcases le_or_gt R b with hRb | hbR_lt
    · calc
        R ≤ b := hRb
        _ = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb0).symm
        _ ≤ Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    · have hdiff0 : 0 ≤ R ^ 2 - b ^ 2 := by nlinarith
      set c : ℝ := Real.sqrt (R ^ 2 - b ^ 2)
      have hc0 : 0 ≤ c := Real.sqrt_nonneg _
      have hca : c ≤ a := by
        change c ≤ orbitDist G (Quotient.mk (orbitRel G X) p.fst) (Quotient.mk (orbitRel G X) q.fst)
        rw [orbitDist_mk]
        refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨g, rfl⟩
        have hRg : R ≤ dist (g • p) q := csInf_le (bddBelow_range_dist_smul_left p q) ⟨g, rfl⟩
        have hsq : R ^ 2 ≤ dist (g • p.fst) q.fst ^ 2 + b ^ 2 := by
          calc
            R ^ 2 ≤ dist (g • p) q ^ 2 := (sq_le_sq₀ hR0 dist_nonneg).mpr hRg
            _ = dist (g • p.fst) q.fst ^ 2 + b ^ 2 := by
              rw [Metric.ProdL2.dist_sq_eq]
              simp [b]
        have hc_sq : c ^ 2 ≤ dist (g • p.fst) q.fst ^ 2 := by
          rw [Real.sq_sqrt hdiff0]
          linarith
        exact (sq_le_sq₀ hc0 dist_nonneg).mp hc_sq
      calc
        R = Real.sqrt (R ^ 2) := (Real.sqrt_sq hR0).symm
        _ = Real.sqrt (c ^ 2 + b ^ 2) := by
          rw [Real.sq_sqrt hdiff0]
          ring_nf
        _ ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
          have hca_sq : c ^ 2 ≤ a ^ 2 := (sq_le_sq₀ hc0 ha0).mpr hca
          exact Real.sqrt_le_sqrt (by linarith)
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨g, rfl⟩
    dsimp only
    rw [Metric.ProdL2.dist_eq, smul_prodL2_fst, smul_prodL2_snd]
    have hag : a ≤ dist (g • p.fst) q.fst := orbitDist_mk_le_dist_smul g p.fst q.fst
    have hag_sq : a ^ 2 ≤ dist (g • p.fst) q.fst ^ 2 := (sq_le_sq₀ ha0 dist_nonneg).mpr hag
    exact Real.sqrt_le_sqrt (by linarith)

/-- **Product-with-trivial-action orbit quotient isometry**: for an isometric action of `G` on `X`
extended trivially to the second factor of `Metric.ProdL2 X Y`, the orbit space
`orbitRel.Quotient G (Metric.ProdL2 X Y)` is isometrically equivalent to
`Metric.ProdL2 (orbitRel.Quotient G X) Y`. -/
@[expose]
def orbitQuotientProdTrivialIsometryEquiv (G X Y : Type*)
    [Group G] [PseudoMetricSpace X] [PseudoMetricSpace Y] [MulAction G X] [IsIsometricSMul G X] :
    orbitRel.Quotient G (Metric.ProdL2 X Y) ≃ᵢ Metric.ProdL2 (orbitRel.Quotient G X) Y where
  toEquiv :=
    { toFun := Quotient.lift (s := orbitRel G (Metric.ProdL2 X Y))
        (fun p : Metric.ProdL2 X Y ↦
          (⟨Quotient.mk (orbitRel G X) p.fst, p.snd⟩ : Metric.ProdL2 (orbitRel.Quotient G X) Y))
        fun _ _ h ↦ by
          rcases h with ⟨g, hg⟩
          ext
          · exact Quotient.sound (s := orbitRel G X) ⟨g, congrArg Metric.ProdL2.fst hg⟩
          · exact (congrArg Metric.ProdL2.snd hg).symm
      invFun := fun r : Metric.ProdL2 (orbitRel.Quotient G X) Y ↦
        Quotient.map' (s₁ := orbitRel G X) (s₂ := orbitRel G (Metric.ProdL2 X Y))
          (fun x : X ↦ (⟨x, r.snd⟩ : Metric.ProdL2 X Y))
          (fun _ _ h ↦ by
            rcases h with ⟨g, hg⟩
            exact ⟨g, by simp only [smul_prodL2_mk, hg]⟩) r.fst
      left_inv := fun q ↦ Quotient.inductionOn q fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨q, _⟩ ↦ Quotient.inductionOn q fun _ ↦ rfl }
  isometry_toFun := Isometry.of_dist_eq fun q₁ q₂ ↦ by
    refine Quotient.inductionOn₂ q₁ q₂ fun p q ↦ ?_
    change dist (⟨Quotient.mk (orbitRel G X) p.fst, p.snd⟩ :
        Metric.ProdL2 (orbitRel.Quotient G X) Y)
      ⟨Quotient.mk (orbitRel G X) q.fst, q.snd⟩ =
      orbitDist G (Quotient.mk (orbitRel G (Metric.ProdL2 X Y)) p)
        (Quotient.mk (orbitRel G (Metric.ProdL2 X Y)) q)
    rw [Metric.ProdL2.dist_eq, orbitDist_prodL2_mk]
    rfl

/-- Definitional unfolding of `MulAction.orbitQuotientProdTrivialIsometryEquiv`. -/
theorem orbitQuotientProdTrivialIsometryEquiv_def (G X Y : Type*)
    [Group G] [PseudoMetricSpace X] [PseudoMetricSpace Y] [MulAction G X] [IsIsometricSMul G X] :
    (orbitQuotientProdTrivialIsometryEquiv G X Y).toFun =
      Quotient.lift (s := orbitRel G (Metric.ProdL2 X Y))
        (fun p : Metric.ProdL2 X Y ↦
          (⟨Quotient.mk (orbitRel G X) p.fst, p.snd⟩ : Metric.ProdL2 (orbitRel.Quotient G X) Y))
        fun _ _ h ↦ by
          rcases h with ⟨g, hg⟩
          ext
          · exact Quotient.sound (s := orbitRel G X) ⟨g, congrArg Metric.ProdL2.fst hg⟩
          · exact (congrArg Metric.ProdL2.snd hg).symm := rfl

/-- Evaluation of `MulAction.orbitQuotientProdTrivialIsometryEquiv` on an orbit class. -/
@[simp]
theorem orbitQuotientProdTrivialIsometryEquiv_mk (G X Y : Type*)
    [Group G] [PseudoMetricSpace X] [PseudoMetricSpace Y] [MulAction G X] [IsIsometricSMul G X]
    (p : Metric.ProdL2 X Y) :
    orbitQuotientProdTrivialIsometryEquiv G X Y
        (Quotient.mk (orbitRel G (Metric.ProdL2 X Y)) p) =
      ⟨Quotient.mk (orbitRel G X) p.fst, p.snd⟩ := rfl

/-- Evaluation of the inverse of `MulAction.orbitQuotientProdTrivialIsometryEquiv` on a pair of
an orbit class and a point of `Y`. -/
@[simp]
theorem orbitQuotientProdTrivialIsometryEquiv_symm_mk (G X Y : Type*)
    [Group G] [PseudoMetricSpace X] [PseudoMetricSpace Y] [MulAction G X] [IsIsometricSMul G X]
    (x : X) (y : Y) :
    (orbitQuotientProdTrivialIsometryEquiv G X Y).symm ⟨Quotient.mk (orbitRel G X) x, y⟩ =
      Quotient.mk (orbitRel G (Metric.ProdL2 X Y)) ⟨x, y⟩ := rfl

end ProdL2Trivial

/-! ### Normal-Subgroup Iterated Orbit Quotients -/

section NormalQuotient

/-- Scoped `IsIsometricSMul` for the restricted action of a subgroup `H ≤ G` on `X`. -/
scoped instance instIsIsometricSMulSubgroup {G X : Type*} [Group G] (H : Subgroup G)
    [PseudoEMetricSpace X] [MulAction G X] [IsIsometricSMul G X] :
    IsIsometricSMul H X where
  isometry_smul h := isometry_smul (X := X) (h : G)

/-- Scoped `IsIsometricSMul` for the descended action of `G ⧸ N` on `orbitRel.Quotient N X` when
`N` is a normal subgroup of `G` acting by isometries on `X`. -/
scoped instance instIsIsometricSMulQuotientGroup {G X : Type*} [Group G]
    (N : Subgroup G) [N.Normal] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X] :
    IsIsometricSMul (G ⧸ N) (orbitRel.Quotient N X) where
  isometry_smul qg := by
    refine QuotientGroup.induction_on qg fun g ↦ Isometry.of_dist_eq fun q₁ q₂ ↦ ?_
    refine Quotient.inductionOn₂ q₁ q₂ fun x y ↦ ?_
    change orbitDist N ((g : G ⧸ N) • (Quotient.mk'' x : orbitRel.Quotient N X))
        ((g : G ⧸ N) • (Quotient.mk'' y : orbitRel.Quotient N X)) =
      orbitDist N (Quotient.mk'' x) (Quotient.mk'' y)
    rw [orbitRel.Quotient.mk_smul_mk, orbitRel.Quotient.mk_smul_mk]
    change orbitDist N (Quotient.mk (orbitRel N X) (g • x))
        (Quotient.mk (orbitRel N X) (g • y)) =
      orbitDist N (Quotient.mk (orbitRel N X) x) (Quotient.mk (orbitRel N X) y)
    rw [orbitDist_mk, orbitDist_mk]
    let conjN : N ≃ N :=
      { toFun := fun n ↦ ⟨g⁻¹ * (n : G) * g, ‹N.Normal›.conj_mem' (n : G) n.2 g⟩
        invFun := fun n ↦ ⟨g * (n : G) * g⁻¹, ‹N.Normal›.conj_mem (n : G) n.2 g⟩
        left_inv := fun ⟨n, _⟩ ↦ Subtype.ext (by simp [mul_assoc])
        right_inv := fun ⟨n, _⟩ ↦ Subtype.ext (by simp [mul_assoc]) }
    have hfun : (fun n : N ↦ dist (n • (g • x)) (g • y)) =
        (fun m : N ↦ dist (m • x) y) ∘ conjN := by
      ext n
      simp only [Function.comp_apply, Subgroup.smul_def, conjN, Equiv.coe_fn_mk]
      rw [← dist_smul g⁻¹, inv_smul_smul, mul_smul, mul_smul]
    rw [hfun, conjN.surjective.range_comp]

private lemma orbitDist_normalQuotient_mk_mk {G X : Type*} [Group G]
    (N : Subgroup G) [N.Normal] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
    (x y : X) :
    orbitDist (G ⧸ N)
        (Quotient.mk (orbitRel (G ⧸ N) (orbitRel.Quotient N X)) (Quotient.mk (orbitRel N X) x))
        (Quotient.mk (orbitRel (G ⧸ N) (orbitRel.Quotient N X)) (Quotient.mk (orbitRel N X) y)) =
      orbitDist G (Quotient.mk (orbitRel G X) x) (Quotient.mk (orbitRel G X) y) := by
  rw [orbitDist_mk, orbitDist_mk]
  have hfun :
      (fun g : G ↦
          dist ((g : G ⧸ N) • Quotient.mk (orbitRel N X) x) (Quotient.mk (orbitRel N X) y)) =
        fun g : G ↦ sInf (Set.range fun n : N ↦ dist (((n : G) * g) • x) y) := by
    ext g
    change orbitDist N ((g : G ⧸ N) • (Quotient.mk'' x : orbitRel.Quotient N X))
        (Quotient.mk'' y) = _
    rw [orbitRel.Quotient.mk_smul_mk]
    change orbitDist N (Quotient.mk (orbitRel N X) (g • x)) (Quotient.mk (orbitRel N X) y) = _
    rw [orbitDist_mk]
    simp only [Subgroup.smul_def, mul_smul]
  rw [← QuotientGroup.mk_surjective.range_comp, Function.comp_def, hfun]
  have hbddG : BddBelow
      (Set.range fun g' : G ↦ sInf (Set.range fun n : N ↦ dist (((n : G) * g') • x) y)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨g', rfl⟩
    refine le_csInf ⟨dist ((((1 : N) : G) * g') • x) y, ⟨(1 : N), rfl⟩⟩ ?_
    rintro _ ⟨_, rfl⟩
    exact dist_nonneg
  refine le_antisymm ?_ ?_
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨g, rfl⟩
    calc
      sInf (Set.range fun g' : G ↦ sInf (Set.range fun n : N ↦ dist (((n : G) * g') • x) y))
        ≤ sInf (Set.range fun n : N ↦ dist (((n : G) * g) • x) y) :=
          csInf_le hbddG (Set.mem_range_self g)
      _ ≤ dist ((((1 : N) : G) * g) • x) y :=
          csInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩ (Set.mem_range_self (1 : N))
      _ = dist (g • x) y := by simp
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨g, rfl⟩
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨n, rfl⟩
    exact csInf_le (bddBelow_range_dist_smul_left x y) ⟨(n : G) * g, rfl⟩

/-- **Normal-subgroup iterated orbit quotient isometry**: for a normal subgroup `N` of `G` acting
by isometries on `X`, the iterated orbit space `orbitRel.Quotient (G ⧸ N) (orbitRel.Quotient N X)`
is isometrically equivalent to `orbitRel.Quotient G X`. -/
@[expose]
def orbitQuotientNormalQuotientIsometryEquiv (G : Type*) [Group G] (N : Subgroup G) [N.Normal]
    (X : Type*) [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X] :
    orbitRel.Quotient (G ⧸ N) (orbitRel.Quotient N X) ≃ᵢ orbitRel.Quotient G X where
  toEquiv :=
    { toFun := Quotient.lift (s := orbitRel (G ⧸ N) (orbitRel.Quotient N X))
        (Quotient.lift (s := orbitRel N X) (Quotient.mk (orbitRel G X)) fun _ _ h ↦ by
          rcases h with ⟨n, hn⟩
          exact Quotient.sound (s := orbitRel G X) ⟨(n : G), hn⟩)
        fun q₁ q₂ h ↦ by
          rcases h with ⟨qg, hqg⟩
          refine QuotientGroup.induction_on qg (fun g hqg' ↦ ?_) hqg
          refine Quotient.inductionOn₂ q₁ q₂ (fun x y hqg'' ↦ ?_) hqg'
          change (g : G ⧸ N) • (Quotient.mk'' y : orbitRel.Quotient N X) = Quotient.mk'' x at hqg''
          rw [orbitRel.Quotient.mk_smul_mk] at hqg''
          obtain ⟨n, hn⟩ := Quotient.exact hqg''
          refine Quotient.sound (s := orbitRel G X) ⟨((n⁻¹ : N) : G) * g, ?_⟩
          simp only [Subgroup.smul_def, Subgroup.coe_inv, mul_smul] at hn ⊢
          rw [← hn, ← mul_smul, inv_mul_cancel, one_smul]
      invFun := Quotient.lift (s := orbitRel G X)
        (fun x : X ↦
          Quotient.mk (orbitRel (G ⧸ N) (orbitRel.Quotient N X)) (Quotient.mk (orbitRel N X) x))
        fun _ _ h ↦ by
          rcases h with ⟨g, hg⟩
          exact Quotient.sound (s := orbitRel (G ⧸ N) (orbitRel.Quotient N X)) ⟨(g : G ⧸ N), by
            change (g : G ⧸ N) • (Quotient.mk'' _ : orbitRel.Quotient N X) = Quotient.mk'' _
            rw [orbitRel.Quotient.mk_smul_mk]
            exact congrArg (Quotient.mk (orbitRel N X)) hg⟩
      left_inv := fun Q ↦ Quotient.inductionOn Q fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
  isometry_toFun := Isometry.of_dist_eq fun Q₁ Q₂ ↦ by
    refine Quotient.inductionOn₂ Q₁ Q₂ fun q₁ q₂ ↦ ?_
    refine Quotient.inductionOn₂ q₁ q₂ fun x y ↦ ?_
    exact (orbitDist_normalQuotient_mk_mk N x y).symm

/-- Definitional unfolding of `MulAction.orbitQuotientNormalQuotientIsometryEquiv`. -/
theorem orbitQuotientNormalQuotientIsometryEquiv_def (G : Type*) [Group G] (N : Subgroup G)
    [N.Normal] (X : Type*) [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X] :
    (orbitQuotientNormalQuotientIsometryEquiv G N X).toFun =
      Quotient.lift (s := orbitRel (G ⧸ N) (orbitRel.Quotient N X))
        (Quotient.lift (s := orbitRel N X) (Quotient.mk (orbitRel G X)) fun _ _ h ↦ by
          rcases h with ⟨n, hn⟩
          exact Quotient.sound (s := orbitRel G X) ⟨(n : G), hn⟩)
        fun q₁ q₂ h ↦ by
          rcases h with ⟨qg, hqg⟩
          refine QuotientGroup.induction_on qg (fun g hqg' ↦ ?_) hqg
          refine Quotient.inductionOn₂ q₁ q₂ (fun x y hqg'' ↦ ?_) hqg'
          change (g : G ⧸ N) • (Quotient.mk'' y : orbitRel.Quotient N X) = Quotient.mk'' x at hqg''
          rw [orbitRel.Quotient.mk_smul_mk] at hqg''
          obtain ⟨n, hn⟩ := Quotient.exact hqg''
          refine Quotient.sound (s := orbitRel G X) ⟨((n⁻¹ : N) : G) * g, ?_⟩
          simp only [Subgroup.smul_def, Subgroup.coe_inv, mul_smul] at hn ⊢
          rw [← hn, ← mul_smul, inv_mul_cancel, one_smul] := rfl

/-- Evaluation of `MulAction.orbitQuotientNormalQuotientIsometryEquiv` on iterated orbit
classes. -/
@[simp]
theorem orbitQuotientNormalQuotientIsometryEquiv_mk_mk (G : Type*) [Group G] (N : Subgroup G)
    [N.Normal] (X : Type*) [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X] (x : X) :
    orbitQuotientNormalQuotientIsometryEquiv G N X
        (Quotient.mk (orbitRel (G ⧸ N) (orbitRel.Quotient N X)) (Quotient.mk (orbitRel N X) x)) =
      Quotient.mk (orbitRel G X) x := rfl

/-- Evaluation of the inverse of `MulAction.orbitQuotientNormalQuotientIsometryEquiv` on an orbit
class. -/
@[simp]
theorem orbitQuotientNormalQuotientIsometryEquiv_symm_mk (G : Type*) [Group G] (N : Subgroup G)
    [N.Normal] (X : Type*) [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X] (x : X) :
    (orbitQuotientNormalQuotientIsometryEquiv G N X).symm (Quotient.mk (orbitRel G X) x) =
      Quotient.mk (orbitRel (G ⧸ N) (orbitRel.Quotient N X)) (Quotient.mk (orbitRel N X) x) := rfl

end NormalQuotient

/-! ### Trivial-Action Orbit Quotient Isometry -/

section TrivialAction

/-- If `G` acts trivially on a pseudometric space `X`, the orbit quotient `orbitRel.Quotient G X`
is isometrically equivalent to `X`. -/
@[expose]
def orbitQuotientTrivialIsometryEquiv (G X : Type*) [Group G] [PseudoMetricSpace X]
    [MulAction G X] [IsIsometricSMul G X] (htriv : ∀ (g : G) (x : X), g • x = x) :
    orbitRel.Quotient G X ≃ᵢ X where
  toEquiv :=
    { toFun := Metric.orbitDescend (G := G) (fun x : X ↦ x) htriv
      invFun := Quotient.mk (orbitRel G X)
      left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  isometry_toFun := Isometry.of_dist_eq fun q₁ q₂ ↦ by
    refine Quotient.inductionOn₂ q₁ q₂ fun x y ↦ ?_
    change dist (Metric.orbitDescend (G := G) (fun z : X ↦ z) htriv (Quotient.mk (orbitRel G X) x))
        (Metric.orbitDescend (G := G) (fun z : X ↦ z) htriv (Quotient.mk (orbitRel G X) y)) =
      orbitDist G (Quotient.mk (orbitRel G X) x) (Quotient.mk (orbitRel G X) y)
    rw [Metric.orbitDescend_mk, Metric.orbitDescend_mk, orbitDist_mk]
    have hrange : (Set.range fun g : G ↦ dist (g • x) y) = {dist x y} := by
      ext r
      simp only [Set.mem_range, htriv, exists_const, Set.mem_singleton_iff, eq_comm]
    rw [hrange, csInf_singleton]

/-- Definitional unfolding of `MulAction.orbitQuotientTrivialIsometryEquiv`. -/
theorem orbitQuotientTrivialIsometryEquiv_def (G X : Type*) [Group G] [PseudoMetricSpace X]
    [MulAction G X] [IsIsometricSMul G X] (htriv : ∀ (g : G) (x : X), g • x = x) :
    (orbitQuotientTrivialIsometryEquiv G X htriv).toFun =
      Metric.orbitDescend (G := G) (fun x : X ↦ x) htriv := rfl

/-- Evaluation of `MulAction.orbitQuotientTrivialIsometryEquiv` on an orbit class. -/
@[simp]
theorem orbitQuotientTrivialIsometryEquiv_apply (G X : Type*) [Group G] [PseudoMetricSpace X]
    [MulAction G X] [IsIsometricSMul G X] (htriv : ∀ (g : G) (x : X), g • x = x) (x : X) :
    orbitQuotientTrivialIsometryEquiv G X htriv (Quotient.mk (orbitRel G X) x) = x := rfl

/-- Evaluation of the inverse of `MulAction.orbitQuotientTrivialIsometryEquiv` at a point. -/
@[simp]
theorem orbitQuotientTrivialIsometryEquiv_symm_apply (G X : Type*) [Group G] [PseudoMetricSpace X]
    [MulAction G X] [IsIsometricSMul G X] (htriv : ∀ (g : G) (x : X), g • x = x) (x : X) :
    (orbitQuotientTrivialIsometryEquiv G X htriv).symm x = Quotient.mk (orbitRel G X) x := rfl

end TrivialAction

end MulAction

namespace Metric

open scoped MulAction

/-! ### Hilbertian Bi-Lipschitz Distortion of Orbit Quotients -/

section OrbitHilbertDistortion

/-- Equivariant isometric equivalences preserve the Hilbertian bi-Lipschitz distortion of orbit
quotients. -/
theorem hilbertDistortion_orbitRelQuotient_eq_of_equivariant
    {G X H Y : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
    [Group H] [PseudoMetricSpace Y] [MulAction H Y] [IsIsometricSMul H Y]
    (φ : G ≃* H) (e : X ≃ᵢ Y) (he : ∀ (g : G) (x : X), e (g • x) = φ g • e x) :
    hilbertDistortion (MulAction.orbitRel.Quotient G X) =
      hilbertDistortion (MulAction.orbitRel.Quotient H Y) :=
  hilbertDistortion_eq_of_isometryEquiv (MulAction.orbitQuotientIsometryEquiv φ e he)

/-- Submetric-equivariant isometric embeddings induce monotonicity of Hilbertian distortion on
orbit quotients. -/
theorem hilbertDistortion_orbitRelQuotient_le_of_submetric
    {H S G X : Type*} [Group H] [PseudoMetricSpace S] [MulAction H S] [IsIsometricSMul H S]
    [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
    {φ : H →* G} {ι : S → X} (hι : Isometry ι)
    (heq : ∀ (h : H) (s : S), ι (h • s) = φ h • ι s)
    (hsub : ∀ (s₁ s₂ : S) (g : G), ∃ h : H, dist (h • s₁) s₂ ≤ dist (g • ι s₁) (ι s₂)) :
    hilbertDistortion (MulAction.orbitRel.Quotient H S) ≤
      hilbertDistortion (MulAction.orbitRel.Quotient G X) :=
  hilbertDistortion_isometry (MulAction.isometry_orbitDescend_of_submetric hι heq hsub)

/-- Hilbertian distortion of the orbit quotient of `Metric.ProdL2 X Y` when `G` acts by
isometries on `X` and trivially on `Y`. -/
theorem hilbertDistortion_orbitRelQuotient_prodL2_trivial (G X Y : Type*)
    [Group G] [PseudoMetricSpace X] [Nonempty X] [PseudoMetricSpace Y] [Nonempty Y]
    [MulAction G X] [IsIsometricSMul G X] :
    hilbertDistortion (MulAction.orbitRel.Quotient G (ProdL2 X Y)) =
      max (hilbertDistortion (MulAction.orbitRel.Quotient G X)) (hilbertDistortion Y) := by
  have : Nonempty (MulAction.orbitRel.Quotient G X) :=
    ‹Nonempty X›.map (Quotient.mk (MulAction.orbitRel G X))
  rw [hilbertDistortion_eq_of_isometryEquiv (MulAction.orbitQuotientProdTrivialIsometryEquiv G X Y),
    hilbertDistortion_prodL2]

/-- Taking iterated orbit quotients by a normal subgroup `N` and by `G ⧸ N` preserves the
Hilbertian distortion of `MulAction.orbitRel.Quotient G X`. -/
theorem hilbertDistortion_orbitRelQuotient_quotientGroup
    (G : Type*) [Group G] (N : Subgroup G) [N.Normal]
    (X : Type*) [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X] :
    hilbertDistortion (MulAction.orbitRel.Quotient (G ⧸ N) (MulAction.orbitRel.Quotient N X)) =
      hilbertDistortion (MulAction.orbitRel.Quotient G X) :=
  hilbertDistortion_eq_of_isometryEquiv (MulAction.orbitQuotientNormalQuotientIsometryEquiv G N X)

/-- A trivial isometric group action preserves Hilbertian bi-Lipschitz distortion on the orbit
quotient. -/
theorem hilbertDistortion_orbitRelQuotient_trivial (G X : Type*) [Group G] [PseudoMetricSpace X]
    [MulAction G X] [IsIsometricSMul G X] (htriv : ∀ (g : G) (x : X), g • x = x) :
    hilbertDistortion (MulAction.orbitRel.Quotient G X) = hilbertDistortion X :=
  hilbertDistortion_eq_of_isometryEquiv (MulAction.orbitQuotientTrivialIsometryEquiv G X htriv)

/-- Quotienting `Metric.DoubleGluedSpace Y Z` by the sheet-exchange action of `ℤˣ` preserves the
Hilbertian distortion of `Y`. -/
theorem hilbertDistortion_orbitRelQuotient_doubleGluedSpace (Y : Type*) [MetricSpace Y]
    (Z : Set Y) [Nonempty Z] :
    hilbertDistortion (MulAction.orbitRel.Quotient ℤˣ (DoubleGluedSpace Y Z)) =
      hilbertDistortion Y :=
  hilbertDistortion_eq_of_isometryEquiv (DoubleGluedSpace.orbitQuotientIsometryEquiv Y Z)

open scoped PaperLib.MulAction in
/-- The sign-orbit space $\mathbb{R} / \mathbb{Z}^\times$ has Hilbertian bi-Lipschitz
distortion equal to `1`. -/
theorem hilbertDistortion_orbitRelQuotient_units_int_real :
    hilbertDistortion (MulAction.orbitRel.Quotient ℤˣ ℝ) = 1 := by
  refine le_antisymm ?_ (one_le_hilbertDistortion _)
  have habs_inv : ∀ (u : ℤˣ) (x : ℝ), |u • x| = |x| := by
    intro u x
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.neg_smul]
  have hiso : Isometry (orbitDescend (G := ℤˣ) (abs : ℝ → ℝ) habs_inv) := by
    refine Isometry.of_dist_eq fun q₁ q₂ ↦ ?_
    refine Quotient.inductionOn₂ q₁ q₂ fun x y ↦ ?_
    rw [orbitDescend_mk, orbitDescend_mk]
    change dist |x| |y| =
      PaperLib.MulAction.orbitDist ℤˣ (Quotient.mk (MulAction.orbitRel ℤˣ ℝ) x)
        (Quotient.mk (MulAction.orbitRel ℤˣ ℝ) y)
    rw [Real.dist_eq, PaperLib.MulAction.orbitDist_units_int_real_mk]
  exact (hilbertDistortion_isometry hiso).trans_eq hilbertDistortion_real

end OrbitHilbertDistortion

end Metric
