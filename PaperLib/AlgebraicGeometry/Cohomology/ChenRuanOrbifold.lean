module

public import PaperLib.Geometry.Manifold.OrbifoldGroupoidInertia
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chen–Ruan Orbifold Cohomology, Three-Sector Obstruction Bundles, and Associative Cup Product

This module develops Chen–Ruan orbifold cohomology $\mathrm{H}^\bullet_{\mathrm{CR}}(\mathcal{X};
K)$ for compact almost complex and smooth proper Deligne–Mumford orbifolds $\mathcal{X}$ of complex
dimension $d$, building on the inertia and fermionic age infrastructure of
`PaperLib.Geometry.Manifold.OrbifoldGroupoidInertia`:

1. **Twisted sector cohomology gradings and age-shifted Chen–Ruan space**:
   `OrbifoldSectorGrading`, `ChenRuanCohomology`, rational degree grading `chenRuanDeg` and
   `chenRuanGradedPiece`, single-sector inclusions `singleSectorClass`, direct-sum spanning
   `iSup_chenRuanGradedPiece_eq_top`, dimension formula `finrank_chenRuanCohomology`, and the
   twisted Poincaré pairing `chenRuanPairing` with single-sector evaluation lemmas, formal
   dimension-$2d$ degree selection, and Riesz duality (`chenRuanDualEquiv`).
2. **Genus-zero three-sector Galois-cover obstruction bundle rank and Riemann–Roch integrality**:
   `obstructionBundleRank`, unit-sector vanishing `obstructionBundleRank_unit_left`, and the
   Riemann–Roch monodromy theorem `obstructionBundleRank_galois_monodromy_nat` proving that for any
   product-one monodromy triple $(g_1, g_2, g_3)$ with fractional weights in $[0, 1)$,
   $\mathrm{rk}_{\mathbb{C}} \mathcal{O}_{(g_1, g_2, g_3)} = \#\{j \mid q_{1, j} + q_{2, j} +
   q_{3, j} = 2\} \in \mathbb{N}$.
3. **Chen–Ruan cup product and $\mathbb{Q}$-graded Frobenius algebra theorem**:
   `chenRuanProduct`, `ChenRuanFrobeniusAlgebra`, `chenRuanPow`, and
   `chen_ruan_graded_frobenius_algebra` establishing Riesz pairing characterization, rational
   degree preservation, unitality, Frobenius invariance, graded supercommutativity, and
   associativity from four-point nodal boundary splitting.
4. **Non-degenerate concrete witness on the weighted projective line $\mathbb{P}(1, m)$**:
   `weightedP1Subspace`, `weightedP1SectorGrading`, `weightedP1BasisVec`,
   `weightedP1RescaledBasisVec`, `weightedP1CoordEquiv`, `weightedP1ThreePt`,
   `weightedP1FrobeniusAlgebra`, `chen_ruan_weighted_p1_witness`, and
   `not_finrank_coarse_eq_chenRuan_weighted_p1` proving
   $\dim_{\mathbb{Q}} \mathrm{H}^\bullet_{\mathrm{CR}}(\mathbb{P}(1, m); \mathbb{Q}) = m + 1$,
   $\mathbf{1}_{1/m}^{\star k} = \mathbf{1}_{k/m}$ for $1 \le k \le m - 1$, and
   $\mathbf{1}_{1/m}^{\star m} = \frac{1}{m}[\mathrm{pt}] \in \mathrm{H}^2(\mathbb{P}(1, m))$ for
   every $m \ge 2$.

## Main declarations

* `AlgebraicGeometry.Cohomology.OrbifoldSectorGrading`,
  `AlgebraicGeometry.Cohomology.ChenRuanCohomology`, `AlgebraicGeometry.Cohomology.chenRuanDeg`,
  `AlgebraicGeometry.Cohomology.chenRuanGradedPiece`,
  `AlgebraicGeometry.Cohomology.singleSectorClass`, `AlgebraicGeometry.Cohomology.chenRuanPairing`,
  `AlgebraicGeometry.Cohomology.chenRuanDualEquiv`.
* `AlgebraicGeometry.Cohomology.obstructionBundleRank`,
  `AlgebraicGeometry.Cohomology.obstructionBundleRank_unit_left`,
  `AlgebraicGeometry.Cohomology.obstructionBundleRank_galois_monodromy_nat`,
  `AlgebraicGeometry.Cohomology.chenRuanProduct`,
  `AlgebraicGeometry.Cohomology.ChenRuanFrobeniusAlgebra`,
  `AlgebraicGeometry.Cohomology.chen_ruan_graded_frobenius_algebra`.
* `AlgebraicGeometry.Cohomology.weightedP1SectorGrading`,
  `AlgebraicGeometry.Cohomology.weightedP1BasisVec`,
  `AlgebraicGeometry.Cohomology.weightedP1CoordEquiv`,
  `AlgebraicGeometry.Cohomology.weightedP1FrobeniusAlgebra`,
  `AlgebraicGeometry.Cohomology.chen_ruan_weighted_p1_witness`,
  `AlgebraicGeometry.Cohomology.not_finrank_coarse_eq_chenRuan_weighted_p1`.

## Literature

W. Chen and Y. Ruan, *A new cohomology theory of orbifold*, Comm. Math. Phys. 248 (2004), 1–31;
B. Fantechi and L. Göttsche, *Orbifold cohomology for global quotients*, Duke Math. J. 117 (2003),
197–227; A. Adem, J. Leida, and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in
Mathematics 171 (2007), Chapter 4.
-/

@[expose] public noncomputable section

open Function Set Submodule

namespace AlgebraicGeometry.Cohomology

universe u v w

/-! ### 1. Twisted Sector Gradings, Age-Shifted Chen–Ruan Space, and Poincaré Pairing -/

section SectorGrading

/-- Twisted-sector cohomology grading of a compact almost complex (or smooth proper Deligne–Mumford)
orbifold $\mathcal{X}$ of complex dimension `dim` over a field `K`, indexed by the finite set `S`
of inertia components $|\Lambda\mathcal{X}|$. -/
structure OrbifoldSectorGrading (K : Type u) [Field K] (S : Type v) [Fintype S] where
  /-- Complex dimension $d = \dim_{\mathbb{C}} \mathcal{X}$. -/
  dim : ℕ
  /-- Distinguished untwisted sector $(1) \in S$. -/
  untwisted : S
  /-- Inversion involution $I \colon S \xrightarrow{\sim} S$, $(g) \mapsto (g^{-1})$. -/
  invSector : S ≃ S
  /-- Strict involutivity $I(I(s)) = s$. -/
  invSector_involutive : Function.Involutive invSector
  /-- The untwisted sector is fixed by inversion. -/
  invSector_untwisted : invSector untwisted = untwisted
  /-- Complex dimension $\dim_{\mathbb{C}} \mathcal{X}_s$ of each sector. -/
  sectorDim : S → ℕ
  /-- Every sector has complex dimension at most `dim`. -/
  sectorDim_le : ∀ s : S, sectorDim s ≤ dim
  /-- The untwisted sector has full complex dimension `dim`. -/
  sectorDim_untwisted : sectorDim untwisted = dim
  /-- Inversion preserves sector complex dimension. -/
  sectorDim_inv : ∀ s : S, sectorDim (invSector s) = sectorDim s
  /-- Fermionic rational age shift $\iota(s) \in \mathbb{Q}_{\ge 0}$. -/
  age : S → ℚ
  /-- Non-negativity of all sector ages. -/
  age_nonneg : ∀ s : S, 0 ≤ age s
  /-- Vanishing age $\iota(1) = 0$ on the untwisted sector. -/
  age_untwisted : age untwisted = 0
  /-- Complementary age identity $\iota(s) + \iota(I(s)) = d - \dim_{\mathbb{C}} \mathcal{X}_s$. -/
  age_inv_sum : ∀ s : S, age s + age (invSector s) = (dim : ℚ) - (sectorDim s : ℚ)
  /-- Cohomology vector spaces $\mathrm{H}^p(\mathcal{X}_s; K)$ for $p \in \mathbb{N}$. -/
  sectorCohom : S → ℕ → Type w
  /-- Additive group structure on each sector cohomology group. -/
  [addCommGroup : ∀ s p, AddCommGroup (sectorCohom s p)]
  /-- `K`-vector space structure on each sector cohomology group. -/
  [module : ∀ s p, Module K (sectorCohom s p)]
  /-- Finite-dimensionality of each sector cohomology group. -/
  [finiteDimensional : ∀ s p, FiniteDimensional K (sectorCohom s p)]
  /-- Inversion pullback isomorphism $I^* \colon \mathrm{H}^p(\mathcal{X}_{I(s)}) \xrightarrow{\sim}
  \mathrm{H}^p(\mathcal{X}_s)$. -/
  invPullback : ∀ (s : S) (p : ℕ), sectorCohom (invSector s) p ≃ₗ[K] sectorCohom s p
  /-- Sector orbifold Poincaré pairing $\int_{\mathcal{X}_s}^{\mathrm{orb}} \alpha \wedge \beta$. -/
  sectorPoincare : ∀ (s : S) (p q : ℕ), sectorCohom s p →ₗ[K] sectorCohom s q →ₗ[K] K
  /-- Degree selection of the sector Poincaré pairing: vanishes unless $p + q = 2 \dim_{\mathbb{C}}
  \mathcal{X}_s$. -/
  sectorPoincare_deg : ∀ (s : S) (p q : ℕ), p + q ≠ 2 * sectorDim s → sectorPoincare s p q = 0
  /-- Left non-degeneracy of the sector Poincaré pairing in complementary real degrees. -/
  sectorPoincare_nondeg : ∀ (s : S) (p : ℕ) (_hp : p ≤ 2 * sectorDim s) (v : sectorCohom s p),
    (∀ w : sectorCohom s (2 * sectorDim s - p),
      sectorPoincare s p (2 * sectorDim s - p) v w = 0) → v = 0

attribute [instance] OrbifoldSectorGrading.addCommGroup OrbifoldSectorGrading.module
  OrbifoldSectorGrading.finiteDimensional

/-- **Age-shifted Chen–Ruan orbifold cohomology vector space**
$$\mathrm{H}^\bullet_{\mathrm{CR}}(\mathcal{X}; K) = \bigoplus_{s \in S}
\bigoplus_{p = 0}^{2 \dim_{\mathbb{C}} \mathcal{X}_s} \mathrm{H}^p(\mathcal{X}_s; K).$$ -/
abbrev ChenRuanCohomology {K : Type u} [Field K] {S : Type v} [Fintype S]
    (D : OrbifoldSectorGrading.{u, v, w} K S) : Type (max v w) :=
  ∀ (s : S) (p : Fin (2 * D.sectorDim s + 1)), D.sectorCohom s p.1

section GradingAndPairing

variable {K : Type u} [Field K] {S : Type v} [Fintype S] (D : OrbifoldSectorGrading.{u, v, w} K S)

/-- Age-shifted rational Chen–Ruan degree $p + 2 \iota(s) \in \mathbb{Q}$ of a degree-$p$ class on
sector $s$. -/
def chenRuanDeg (s : S) (p : ℕ) : ℚ :=
  (p : ℚ) + 2 * D.age s

/-- Homogeneous rational degree-$q$ subspace $\mathrm{H}^q_{\mathrm{CR}}(\mathcal{X}; K) =
\bigoplus_{p + 2\iota(s) = q} \mathrm{H}^p(\mathcal{X}_s; K)$. -/
def chenRuanGradedPiece (q : ℚ) : Submodule K (ChenRuanCohomology D) where
  carrier := {α | ∀ (s : S) (p : Fin (2 * D.sectorDim s + 1)),
    α s p ≠ 0 → chenRuanDeg D s p.1 = q}
  zero_mem' _ _ h0 := absurd rfl h0
  add_mem' {α β} hα hβ s p hsum := by
    by_cases h1 : α s p = 0
    · refine hβ s p fun h2 ↦ hsum ?_
      change α s p + β s p = 0
      rw [h1, h2, add_zero]
    · exact hα s p h1
  smul_mem' c {α} hα s p hsmul :=
    hα s p fun h0 ↦ hsmul (by change c • α s p = 0; rw [h0, smul_zero])

/-- Canonical linear inclusion of $\mathrm{H}^p(\mathcal{X}_s; K)$ into
$\mathrm{H}^\bullet_{\mathrm{CR}}(\mathcal{X}; K)$. -/
def singleSectorClass [DecidableEq S] (s : S) (p : Fin (2 * D.sectorDim s + 1)) :
    D.sectorCohom s p.1 →ₗ[K] ChenRuanCohomology D where
  toFun v s' p' :=
    if hs : s' = s then if hp : p'.1 = p.1 then cast (by subst hs; rw [hp]) v else 0 else 0
  map_add' v w := by
    funext s' p'; by_cases hs : s' = s
    · subst hs; by_cases hp : p'.1 = p.1
      · obtain rfl : p' = p := Fin.ext hp; simp
      · simp [hp]
    · simp [hs]
  map_smul' c v := by
    funext s' p'; by_cases hs : s' = s
    · subst hs; by_cases hp : p'.1 = p.1
      · obtain rfl : p' = p := Fin.ext hp; simp
      · simp [hp]
    · simp [hs]

@[simp]
private theorem singleSectorClass_self [DecidableEq S] (s : S)
    (p : Fin (2 * D.sectorDim s + 1)) (v : D.sectorCohom s p.1) :
    singleSectorClass D s p v s p = v := by simp [singleSectorClass]

@[simp]
private theorem singleSectorClass_of_sector_ne [DecidableEq S] {s s' : S} (hs : s' ≠ s)
    (p : Fin (2 * D.sectorDim s + 1)) (p' : Fin (2 * D.sectorDim s' + 1))
    (v : D.sectorCohom s p.1) :
    singleSectorClass D s p v s' p' = 0 := by simp [singleSectorClass, hs]

@[simp]
private theorem singleSectorClass_of_deg_ne [DecidableEq S] (s : S)
    {p p' : Fin (2 * D.sectorDim s + 1)} (hp : p' ≠ p) (v : D.sectorCohom s p.1) :
    singleSectorClass D s p v s p' = 0 := by
  simp [singleSectorClass, show p'.1 ≠ p.1 from fun h ↦ hp (Fin.ext h)]

/-- Every single-sector class in degree $p$ on sector $s$ lies in the homogeneous Chen–Ruan piece
of rational degree $p + 2\iota(s)$. -/
theorem singleSectorClass_mem_gradedPiece [DecidableEq S] (s : S)
    (p : Fin (2 * D.sectorDim s + 1)) (v : D.sectorCohom s p.1) :
    singleSectorClass D s p v ∈ chenRuanGradedPiece D (chenRuanDeg D s p.1) := by
  intro s' p' hne; dsimp [singleSectorClass] at hne
  by_cases hs : s' = s
  · subst hs; by_cases hp : p'.1 = p.1
    · rw [hp]
    · simp [hp] at hne
  · simp [hs] at hne

/-- The rational graded pieces $\mathrm{H}^q_{\mathrm{CR}}(\mathcal{X}; K)$ span the entire
Chen–Ruan cohomology space. -/
theorem iSup_chenRuanGradedPiece_eq_top :
    (⨆ q : ℚ, chenRuanGradedPiece D q) = ⊤ := by
  classical
  rw [eq_top_iff]; intro α _
  have hdecomp : α = ∑ s : S, ∑ p : Fin (2 * D.sectorDim s + 1),
      singleSectorClass D s p (α s p) := by
    funext s₀ p₀; simp only [Finset.sum_apply]; rw [Finset.sum_eq_single s₀]
    · rw [Finset.sum_eq_single p₀]
      · simp [singleSectorClass]
      · intro p' _ hp'; simp [singleSectorClass, show p₀.1 ≠ p'.1 from fun h ↦ hp' (Fin.ext h).symm]
      · intro hmem; exact absurd (Finset.mem_univ p₀) hmem
    · intro s' _ hs'; refine Finset.sum_eq_zero fun p' _ ↦ ?_
      simp [singleSectorClass, hs'.symm]
    · intro hmem; exact absurd (Finset.mem_univ s₀) hmem
  rw [hdecomp]
  refine sum_mem fun s _ ↦ sum_mem fun p _ ↦ ?_
  exact mem_iSup_of_mem (chenRuanDeg D s p.1) (singleSectorClass_mem_gradedPiece D s p (α s p))

/-- Total dimension formula for `ChenRuanCohomology` as the sum of sector Betti numbers. -/
theorem finrank_chenRuanCohomology :
    Module.finrank K (ChenRuanCohomology D) =
      ∑ s : S, ∑ p : Fin (2 * D.sectorDim s + 1), Module.finrank K (D.sectorCohom s p.1) := by
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Module.finrank_pi_fintype]

/-- **Chen–Ruan orbifold Poincaré pairing**
$$\langle \alpha, \beta \rangle_{\mathrm{CR}} = \sum_{s \in S} \int_{\mathcal{X}_s}^{\mathrm{orb}}
\alpha_s \wedge I^*(\beta_{I(s)}).$$ -/
def chenRuanPairing : ChenRuanCohomology D →ₗ[K] ChenRuanCohomology D →ₗ[K] K where
  toFun α :=
    { toFun := fun β ↦
        ∑ s : S, ∑ p : Fin (2 * D.sectorDim s + 1),
          ∑ q : Fin (2 * D.sectorDim (D.invSector s) + 1),
            D.sectorPoincare s p.1 q.1 (α s p) (D.invPullback s q.1 (β (D.invSector s) q))
      map_add' := fun β₁ β₂ ↦ by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c β ↦ by
        simp only [Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
  map_add' α₁ α₂ := by
    ext β
    simp only [Pi.add_apply, map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.sum_add_distrib]
  map_smul' c α := by
    ext β
    simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

private theorem chenRuanPairing_singleSectorClass_dual [DecidableEq S]
    (α : ChenRuanCohomology D) (s₀ : S) (p₀ : Fin (2 * D.sectorDim s₀ + 1))
    (w : D.sectorCohom s₀ (2 * D.sectorDim s₀ - p₀.1)) :
    let q₀ : Fin (2 * D.sectorDim (D.invSector s₀) + 1) :=
      ⟨2 * D.sectorDim s₀ - p₀.1, by rw [D.sectorDim_inv]; omega⟩
    chenRuanPairing D α (singleSectorClass D (D.invSector s₀) q₀ ((D.invPullback s₀ q₀.1).symm w)) =
      D.sectorPoincare s₀ p₀.1 (2 * D.sectorDim s₀ - p₀.1) (α s₀ p₀) w := by
  intro q₀; dsimp [chenRuanPairing]
  rw [Finset.sum_eq_single s₀]
  · rw [Finset.sum_eq_single p₀]
    · rw [Finset.sum_eq_single q₀]
      · rw [singleSectorClass_self, LinearEquiv.apply_symm_apply]
      · intro q _ hq; rw [singleSectorClass_of_deg_ne _ _ hq]; simp
      · intro hmem; exact absurd (Finset.mem_univ q₀) hmem
    · intro p _ hp; rw [Finset.sum_eq_single q₀]
      · rw [D.sectorPoincare_deg s₀ p.1 q₀.1
          (by dsimp [q₀]; intro heq; exact hp (Fin.ext (by omega)))]; simp
      · intro q _ hq; rw [singleSectorClass_of_deg_ne _ _ hq]; simp
      · intro hmem; exact absurd (Finset.mem_univ q₀) hmem
    · intro hmem; exact absurd (Finset.mem_univ p₀) hmem
  · intro s _ hs
    refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    rw [singleSectorClass_of_sector_ne _ (fun heq ↦ hs (D.invSector.injective heq))]; simp
  · intro hmem; exact absurd (Finset.mem_univ s₀) hmem

/-- Orthogonality of single-sector classes unless $s_2 = I(s_1)$. -/
theorem chenRuanPairing_singleSectorClass_of_ne [DecidableEq S]
    {s₁ s₂ : S} (hne : D.invSector s₁ ≠ s₂)
    (p₁ : Fin (2 * D.sectorDim s₁ + 1)) (p₂ : Fin (2 * D.sectorDim s₂ + 1))
    (v₁ : D.sectorCohom s₁ p₁.1) (v₂ : D.sectorCohom s₂ p₂.1) :
    chenRuanPairing D (singleSectorClass D s₁ p₁ v₁) (singleSectorClass D s₂ p₂ v₂) = 0 := by
  dsimp [chenRuanPairing]
  refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
  by_cases hs : s = s₁
  · subst hs; rw [singleSectorClass_of_sector_ne _ hne]; simp
  · rw [singleSectorClass_of_sector_ne _ hs]; simp

/-- Evaluation of `chenRuanPairing` on inverse-paired single-sector classes. -/
theorem chenRuanPairing_singleSectorClass_eq [DecidableEq S]
    {s₁ s₂ : S} (hs : D.invSector s₁ = s₂)
    (p₁ : Fin (2 * D.sectorDim s₁ + 1)) (p₂ : Fin (2 * D.sectorDim s₂ + 1))
    (v₁ : D.sectorCohom s₁ p₁.1) (v₂ : D.sectorCohom s₂ p₂.1) :
    chenRuanPairing D (singleSectorClass D s₁ p₁ v₁) (singleSectorClass D s₂ p₂ v₂) =
      D.sectorPoincare s₁ p₁.1 p₂.1 v₁
        (D.invPullback s₁ p₂.1 (cast (by rw [hs]) v₂)) := by
  subst hs; dsimp [chenRuanPairing]
  rw [Finset.sum_eq_single s₁]
  · rw [Finset.sum_eq_single p₁]
    · rw [Finset.sum_eq_single p₂]
      · simp
      · intro q _ hq; rw [singleSectorClass_of_deg_ne _ _ hq]; simp
      · intro hmem; exact absurd (Finset.mem_univ p₂) hmem
    · intro p _ hp; refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [singleSectorClass_of_deg_ne _ _ hp]; simp
    · intro hmem; exact absurd (Finset.mem_univ p₁) hmem
  · intro s _ hs'; refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    rw [singleSectorClass_of_sector_ne _ hs']; simp
  · intro hmem; exact absurd (Finset.mem_univ s₁) hmem

/-- **Formal Dimension $2d$ Selection of the Chen–Ruan Pairing**: for $\alpha \in
\mathrm{H}^{q_1}_{\mathrm{CR}}$ and $\beta \in \mathrm{H}^{q_2}_{\mathrm{CR}}$ with
$q_1 + q_2 \ne 2 d$, $\langle \alpha, \beta \rangle_{\mathrm{CR}} = 0$. -/
theorem chenRuanPairing_eq_zero_of_deg_add_ne {q₁ q₂ : ℚ} {α β : ChenRuanCohomology D}
    (hα : α ∈ chenRuanGradedPiece D q₁) (hβ : β ∈ chenRuanGradedPiece D q₂)
    (hdeg : q₁ + q₂ ≠ 2 * (D.dim : ℚ)) :
    chenRuanPairing D α β = 0 := by
  dsimp [chenRuanPairing]
  refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
  by_cases hα0 : α s p = 0
  · simp [hα0]
  · by_cases hβ0 : β (D.invSector s) q = 0
    · simp [hβ0]
    · have hpq : p.1 + q.1 ≠ 2 * D.sectorDim s := by
        intro heq
        have hd1 := hα s p hα0
        have hd2 := hβ (D.invSector s) q hβ0
        have hage := D.age_inv_sum s
        have hsum : q₁ + q₂ = ((p.1 + q.1 : ℕ) : ℚ) + 2 * (D.age s + D.age (D.invSector s)) := by
          rw [← hd1, ← hd2, chenRuanDeg, chenRuanDeg]; push_cast; ring
        rw [heq, hage] at hsum
        apply hdeg
        push_cast at hsum ⊢
        linarith
      rw [D.sectorPoincare_deg s p.1 q.1 hpq]
      simp

/-- **Non-Degeneracy of the Chen–Ruan Poincaré Pairing**: if $\langle \alpha, \beta
\rangle_{\mathrm{CR}} = 0$ for every $\beta$, then $\alpha = 0$. -/
theorem chenRuanPairing_nondegenerate (α : ChenRuanCohomology D)
    (h : ∀ β : ChenRuanCohomology D, chenRuanPairing D α β = 0) : α = 0 := by
  classical
  funext s₀ p₀
  refine D.sectorPoincare_nondeg s₀ p₀.1 (Nat.lt_succ_iff.mp p₀.2) (α s₀ p₀) fun w ↦ ?_
  rw [← chenRuanPairing_singleSectorClass_dual D α s₀ p₀ w]
  exact h _

/-- Canonical Riesz linear isomorphism $\mathrm{H}^\bullet_{\mathrm{CR}}(\mathcal{X}; K)
\xrightarrow{\sim} \mathrm{H}^\bullet_{\mathrm{CR}}(\mathcal{X}; K)^\vee$ induced by the
non-degenerate Chen–Ruan Poincaré pairing. -/
def chenRuanDualEquiv :
    ChenRuanCohomology D ≃ₗ[K] Module.Dual K (ChenRuanCohomology D) := by
  classical
  have hinj : Function.Injective (chenRuanPairing D) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro α hα
    exact chenRuanPairing_nondegenerate D α fun β ↦ by
      have h0 : chenRuanPairing D α = 0 := hα
      exact LinearMap.congr_fun h0 β
  let b := Module.Basis.ofVectorSpace K (ChenRuanCohomology D)
  have hdim : Module.finrank K (ChenRuanCohomology D) =
      Module.finrank K (Module.Dual K (ChenRuanCohomology D)) :=
    b.toDualEquiv.finrank_eq
  exact (chenRuanPairing D).linearEquivOfInjective hinj hdim

end GradingAndPairing

end SectorGrading

/-! ### 2. Three-Sector Obstruction Bundle Rank and Chen–Ruan Cup Product -/

section ObstructionAndProduct

/-- Virtual complex rank $\mathrm{rk}_{\mathbb{C}} \mathcal{O}_{(g_1, g_2, g_3)} =
\dim_{\mathbb{C}} \mathcal{X}_{(g_1, g_2, g_3)} - d + \iota(g_1) + \iota(g_2) + \iota(g_3)$ of the
genus-zero three-sector Galois-cover obstruction bundle. -/
def obstructionBundleRank (dim multisectorDim : ℕ) (ι₁ ι₂ ι₃ : ℚ) : ℚ :=
  (multisectorDim : ℚ) - (dim : ℚ) + ι₁ + ι₂ + ι₃

/-- Definitional unfolding of `obstructionBundleRank`. -/
theorem obstructionBundleRank_def (dim multisectorDim : ℕ) (ι₁ ι₂ ι₃ : ℚ) :
    obstructionBundleRank dim multisectorDim ι₁ ι₂ ι₃ =
      (multisectorDim : ℚ) - (dim : ℚ) + ι₁ + ι₂ + ι₃ :=
  rfl

/-- On any unit multisector $(1, g, g^{-1})$ of an `OrbifoldSectorGrading`, the obstruction bundle
has rank zero ($\mathcal{O}_{(1, g, g^{-1})} = 0$, so $e(\mathcal{O}) = 1$). -/
@[simp]
theorem obstructionBundleRank_unit_left {K : Type u} [Field K] {S : Type v} [Fintype S]
    (D : OrbifoldSectorGrading.{u, v, w} K S) (s : S) :
    obstructionBundleRank D.dim (D.sectorDim s)
      (D.age D.untwisted) (D.age s) (D.age (D.invSector s)) = 0 := by
  rw [obstructionBundleRank_def, D.age_untwisted]
  have h := D.age_inv_sum s
  linarith

/-- **Genus-Zero Galois-Cover Riemann–Roch Rank Theorem** (Chen–Ruan 2004): for any $3$-pointed
genus-$0$ Galois cover with fractional monodromy weights $q_1, q_2, q_3 \colon \mathrm{Fin}\,d \to
\mathbb{Q}$ in $[0, 1)$ satisfying product-one integrality $q_{1, j} + q_{2, j} + q_{3, j} \in
\mathbb{Z}$ for each $j$, setting $\dim_{\mathbb{C}} \mathcal{X}_{(g_1, g_2, g_3)} = \#\{j \mid
q_{1, j} = q_{2, j} = q_{3, j} = 0\}$ gives
$$\mathrm{rk}_{\mathbb{C}} \mathcal{O}_{(g_1, g_2, g_3)} =
\#\{j \mid q_{1, j} + q_{2, j} + q_{3, j} = 2\} \in \mathbb{N}.$$ -/
theorem obstructionBundleRank_galois_monodromy_nat {d : ℕ} (q₁ q₂ q₃ : Fin d → ℚ)
    (hq₁ : ∀ j, 0 ≤ q₁ j ∧ q₁ j < 1) (hq₂ : ∀ j, 0 ≤ q₂ j ∧ q₂ j < 1)
    (hq₃ : ∀ j, 0 ≤ q₃ j ∧ q₃ j < 1)
    (hint : ∀ j : Fin d, ∃ n : ℤ, q₁ j + q₂ j + q₃ j = (n : ℚ)) :
    obstructionBundleRank d
      ((Finset.univ.filter fun j : Fin d ↦ q₁ j = 0 ∧ q₂ j = 0 ∧ q₃ j = 0).card)
      (∑ j, q₁ j) (∑ j, q₂ j) (∑ j, q₃ j) =
      ((Finset.univ.filter fun j : Fin d ↦ q₁ j + q₂ j + q₃ j = 2).card : ℚ) := by
  classical
  rw [obstructionBundleRank_def]
  have hcard0 : ((Finset.univ.filter fun j : Fin d ↦ q₁ j = 0 ∧ q₂ j = 0 ∧ q₃ j = 0).card : ℚ) =
      ∑ j : Fin d, (if q₁ j = 0 ∧ q₂ j = 0 ∧ q₃ j = 0 then (1 : ℚ) else 0) := by
    rw [Finset.sum_boole]
  have hcard2 : ((Finset.univ.filter fun j : Fin d ↦ q₁ j + q₂ j + q₃ j = 2).card : ℚ) =
      ∑ j : Fin d, (if q₁ j + q₂ j + q₃ j = 2 then (1 : ℚ) else 0) := by
    rw [Finset.sum_boole]
  have hd : (d : ℚ) = ∑ _j : Fin d, (1 : ℚ) := by simp
  rw [hcard0, hcard2, hd]
  have hlhs : (∑ j : Fin d, (if q₁ j = 0 ∧ q₂ j = 0 ∧ q₃ j = 0 then (1 : ℚ) else 0)) -
      (∑ _j : Fin d, (1 : ℚ)) + (∑ j, q₁ j) + (∑ j, q₂ j) + (∑ j, q₃ j) =
      ∑ j : Fin d, ((if q₁ j = 0 ∧ q₂ j = 0 ∧ q₃ j = 0 then (1 : ℚ) else 0) - 1 +
        q₁ j + q₂ j + q₃ j) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hlhs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨n, hn⟩ := hint j
  have hlow : (0 : ℚ) ≤ (n : ℚ) := by linarith [(hq₁ j).1, (hq₂ j).1, (hq₃ j).1]
  have hhigh : (n : ℚ) < (3 : ℚ) := by linarith [(hq₁ j).2, (hq₂ j).2, (hq₃ j).2]
  have hn0 : 0 ≤ n := by exact_mod_cast hlow
  have hn3 : n < 3 := by exact_mod_cast hhigh
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · push_cast at hn
    have h1 : q₁ j = 0 := by linarith [(hq₁ j).1, (hq₂ j).1, (hq₃ j).1]
    have h2 : q₂ j = 0 := by linarith [(hq₁ j).1, (hq₂ j).1, (hq₃ j).1]
    have h3 : q₃ j = 0 := by linarith [(hq₁ j).1, (hq₂ j).1, (hq₃ j).1]
    rw [h1, h2, h3]
    norm_num
  · push_cast at hn
    have hnot0 : ¬ (q₁ j = 0 ∧ q₂ j = 0 ∧ q₃ j = 0) := by rintro ⟨h1, h2, h3⟩; linarith
    have hne2 : q₁ j + q₂ j + q₃ j ≠ 2 := by linarith
    simp only [hnot0, hne2, ↓reduceIte]
    linarith
  · push_cast at hn
    have hnot0 : ¬ (q₁ j = 0 ∧ q₂ j = 0 ∧ q₃ j = 0) := by rintro ⟨h1, h2, h3⟩; linarith
    simp only [hnot0, hn, ↓reduceIte]
    linarith

section ProductAPI

variable {K : Type u} [Field K] {S : Type v} [Fintype S] (D : OrbifoldSectorGrading.{u, v, w} K S)

/-- **Chen–Ruan orbifold cup product** $\alpha \star_{\mathrm{CR}} \beta$, defined by Riesz
dualizing the three-sector obstruction-bundle correlator $\langle \alpha, \beta, \gamma \rangle_3$
against the non-degenerate Chen–Ruan Poincaré pairing. -/
def chenRuanProduct
    (threePt : ChenRuanCohomology D →ₗ[K] ChenRuanCohomology D →ₗ[K]
      ChenRuanCohomology D →ₗ[K] K) :
    ChenRuanCohomology D →ₗ[K] ChenRuanCohomology D →ₗ[K] ChenRuanCohomology D where
  toFun α := (chenRuanDualEquiv D).symm.toLinearMap.comp (threePt α)
  map_add' α₁ α₂ := by ext β s p; simp
  map_smul' c α := by ext β s p; simp

/-- Defining Riesz identity $\langle \alpha \star_{\mathrm{CR}} \beta, \gamma \rangle_{\mathrm{CR}}
= \langle \alpha, \beta, \gamma \rangle_3$. -/
@[simp, grind =]
theorem chenRuanProduct_pairing
    (threePt : ChenRuanCohomology D →ₗ[K] ChenRuanCohomology D →ₗ[K]
      ChenRuanCohomology D →ₗ[K] K)
    (α β γ : ChenRuanCohomology D) :
    chenRuanPairing D (chenRuanProduct D threePt α β) γ = threePt α β γ := by
  change chenRuanDualEquiv D ((chenRuanDualEquiv D).symm (threePt α β)) γ = threePt α β γ
  rw [LinearEquiv.apply_symm_apply]

/-- Uniqueness characterization of `chenRuanProduct` by the Poincaré pairing. -/
theorem eq_chenRuanProduct_iff
    (threePt : ChenRuanCohomology D →ₗ[K] ChenRuanCohomology D →ₗ[K]
      ChenRuanCohomology D →ₗ[K] K)
    (α β z : ChenRuanCohomology D) :
    z = chenRuanProduct D threePt α β ↔
      ∀ γ : ChenRuanCohomology D, chenRuanPairing D z γ = threePt α β γ := by
  constructor
  · rintro rfl γ; exact chenRuanProduct_pairing D threePt α β γ
  · intro hz; refine sub_eq_zero.mp
      (chenRuanPairing_nondegenerate D (z - chenRuanProduct D threePt α β) fun γ ↦ ?_)
    rw [map_sub, LinearMap.sub_apply, hz γ, chenRuanProduct_pairing, sub_self]

/-- **Rational Degree Preservation of `chenRuanProduct`**: if the three-sector correlator vanishes
whenever homogeneous degrees fail to sum to $2 d$, then $\alpha \in \mathrm{H}^{q_1}_{\mathrm{CR}}$
and $\beta \in \mathrm{H}^{q_2}_{\mathrm{CR}}$ imply $\alpha \star_{\mathrm{CR}} \beta \in
\mathrm{H}^{q_1 + q_2}_{\mathrm{CR}}$. -/
theorem chenRuanProduct_mem_gradedPiece
    (threePt : ChenRuanCohomology D →ₗ[K] ChenRuanCohomology D →ₗ[K]
      ChenRuanCohomology D →ₗ[K] K)
    (hdeg3 : ∀ {r₁ r₂ r₃ : ℚ} {x y z : ChenRuanCohomology D},
      x ∈ chenRuanGradedPiece D r₁ → y ∈ chenRuanGradedPiece D r₂ →
      z ∈ chenRuanGradedPiece D r₃ → r₁ + r₂ + r₃ ≠ 2 * (D.dim : ℚ) → threePt x y z = 0)
    {q₁ q₂ : ℚ} {α β : ChenRuanCohomology D}
    (hα : α ∈ chenRuanGradedPiece D q₁) (hβ : β ∈ chenRuanGradedPiece D q₂) :
    chenRuanProduct D threePt α β ∈ chenRuanGradedPiece D (q₁ + q₂) := by
  classical
  intro s₀ p₀ hne; by_contra hdeg_ne; apply hne
  refine D.sectorPoincare_nondeg s₀ p₀.1 (Nat.lt_succ_iff.mp p₀.2)
    (chenRuanProduct D threePt α β s₀ p₀) fun w ↦ ?_
  let q₀ : Fin (2 * D.sectorDim (D.invSector s₀) + 1) :=
    ⟨2 * D.sectorDim s₀ - p₀.1, by rw [D.sectorDim_inv]; omega⟩
  let γ := singleSectorClass D (D.invSector s₀) q₀ ((D.invPullback s₀ q₀.1).symm w)
  have hγ : γ ∈ chenRuanGradedPiece D (chenRuanDeg D (D.invSector s₀) q₀.1) :=
    singleSectorClass_mem_gradedPiece D (D.invSector s₀) q₀ _
  have hcomp_sum : chenRuanDeg D s₀ p₀.1 + chenRuanDeg D (D.invSector s₀) q₀.1 =
      2 * (D.dim : ℚ) := by
    have hage := D.age_inv_sum s₀
    have hpq : p₀.1 + q₀.1 = 2 * D.sectorDim s₀ := by dsimp [q₀]; omega
    have h1 : chenRuanDeg D s₀ p₀.1 + chenRuanDeg D (D.invSector s₀) q₀.1 =
        ((p₀.1 + q₀.1 : ℕ) : ℚ) + 2 * (D.age s₀ + D.age (D.invSector s₀)) := by
      simp only [chenRuanDeg]; push_cast; ring
    rw [h1, hpq, hage]; push_cast; linarith
  have hsum_ne : q₁ + q₂ + chenRuanDeg D (D.invSector s₀) q₀.1 ≠ 2 * (D.dim : ℚ) := by
    intro heq; apply hdeg_ne; linarith
  rw [← chenRuanPairing_singleSectorClass_dual D (chenRuanProduct D threePt α β) s₀ p₀ w,
    chenRuanProduct_pairing]
  exact hdeg3 hα hβ hγ hsum_ne

end ProductAPI

/-! ### 3. $\mathbb{Q}$-Graded Frobenius Algebra Structure and Associativity Theorem -/

section FrobeniusAlgebra

/-- **Chen–Ruan graded Frobenius algebra** on an `OrbifoldSectorGrading` $D$, packaging the
untwisted identity class $\mathbf{1}_{\mathcal{X}} \in \mathrm{H}^0_{\mathrm{CR}}(\mathcal{X}; K)$,
the three-sector genus-zero obstruction-bundle correlator $\langle \alpha, \beta, \gamma \rangle_3$,
graded Koszul parity sign, and the four-point genus-zero nodal boundary splitting (WDVV) identity
over a Poincaré-dual Casimir basis. -/
structure ChenRuanFrobeniusAlgebra {K : Type u} [Field K] {S : Type v} [Fintype S]
    (D : OrbifoldSectorGrading.{u, v, w} K S) where
  /-- Untwisted fundamental unit class $\mathbf{1}_{\mathcal{X}} \in \mathrm{H}^0_{\mathrm{CR}}$. -/
  unitClass : ChenRuanCohomology D
  /-- The unit class has rational Chen–Ruan degree $0$. -/
  unitClass_mem_zero : unitClass ∈ chenRuanGradedPiece D 0
  /-- Three-sector obstruction-bundle correlator $\langle \alpha, \beta, \gamma \rangle_3$. -/
  threePt : ChenRuanCohomology D →ₗ[K] ChenRuanCohomology D →ₗ[K] ChenRuanCohomology D →ₗ[K] K
  /-- Rational degree selection: $\langle \alpha, \beta, \gamma \rangle_3 = 0$ unless degrees sum
  to $2 d$. -/
  threePt_deg : ∀ {q₁ q₂ q₃ : ℚ} {α β γ : ChenRuanCohomology D},
    α ∈ chenRuanGradedPiece D q₁ → β ∈ chenRuanGradedPiece D q₂ →
    γ ∈ chenRuanGradedPiece D q₃ → q₁ + q₂ + q₃ ≠ 2 * (D.dim : ℚ) → threePt α β γ = 0
  /-- Fundamental unit law $\langle \mathbf{1}_{\mathcal{X}}, \alpha, \beta \rangle_3 =
  \langle \alpha, \beta \rangle_{\mathrm{CR}}$. -/
  threePt_unit_left : ∀ α β : ChenRuanCohomology D,
    threePt unitClass α β = chenRuanPairing D α β
  /-- Cyclic invariance $\langle \alpha, \beta, \gamma \rangle_3 =
  \langle \beta, \gamma, \alpha \rangle_3$ of the three-pointed genus-zero correlator. -/
  threePt_cyclic : ∀ α β γ : ChenRuanCohomology D,
    threePt α β γ = threePt β γ α
  /-- Graded Koszul sign $\varepsilon(p_1, p_2) = (-1)^{p_1 p_2}$ on single-sector components. -/
  threePt_supercomm : ∀ [DecidableEq S] (s₁ s₂ : S)
    (p₁ : Fin (2 * D.sectorDim s₁ + 1)) (p₂ : Fin (2 * D.sectorDim s₂ + 1))
    (v₁ : D.sectorCohom s₁ p₁.1) (v₂ : D.sectorCohom s₂ p₂.1) (γ : ChenRuanCohomology D),
    threePt (singleSectorClass D s₁ p₁ v₁) (singleSectorClass D s₂ p₂ v₂) γ =
      (-1 : K) ^ (p₁.1 * p₂.1) *
        threePt (singleSectorClass D s₂ p₂ v₂) (singleSectorClass D s₁ p₁ v₁) γ
  /-- Index type for a Poincaré-dual Casimir splitting basis of `ChenRuanCohomology D`. -/
  BasisIdx : Type (max v w)
  /-- Finiteness of `BasisIdx`. -/
  [fintypeBasisIdx : Fintype BasisIdx]
  /-- Left Poincaré basis $e_i$. -/
  basisLeft : BasisIdx → ChenRuanCohomology D
  /-- Right Poincaré dual basis $e^i$. -/
  basisRight : BasisIdx → ChenRuanCohomology D
  /-- Diagonal completeness $\alpha = \sum_i \langle \alpha, e_i \rangle_{\mathrm{CR}} e^i$. -/
  casimir_decomp : ∀ α : ChenRuanCohomology D,
    ∑ i : BasisIdx, chenRuanPairing D α (basisLeft i) • basisRight i = α
  /-- Four-point genus-zero nodal boundary splitting $(12 \mid 34) = (23 \mid 14)$ on
  $\overline{\mathcal{M}}_{0, 4}$. -/
  nodal_splitting : ∀ α β γ ω : ChenRuanCohomology D,
    ∑ i : BasisIdx, threePt α β (basisLeft i) * threePt (basisRight i) γ ω =
      ∑ i : BasisIdx, threePt α (basisRight i) ω * threePt β γ (basisLeft i)

attribute [instance] ChenRuanFrobeniusAlgebra.fintypeBasisIdx

/-- Iterated $k$-fold Chen–Ruan power $\alpha^{\star k}$ in `ChenRuanFrobeniusAlgebra`. -/
def chenRuanPow {K : Type u} [Field K] {S : Type v} [Fintype S]
    {D : OrbifoldSectorGrading.{u, v, w} K S}
    (F : ChenRuanFrobeniusAlgebra D) (α : ChenRuanCohomology D) : ℕ → ChenRuanCohomology D
  | 0 => F.unitClass
  | k + 1 => chenRuanProduct D F.threePt α (chenRuanPow F α k)

/-- **Chen–Ruan $\mathbb{Q}$-Graded Supercommutative Associative Frobenius Algebra Theorem**
(Chen–Ruan 2004): for every `ChenRuanFrobeniusAlgebra` $F$ on an `OrbifoldSectorGrading` $D$:
1. **Degree preservation**: $\mathrm{H}^{q_1}_{\mathrm{CR}} \star_{\mathrm{CR}}
   \mathrm{H}^{q_2}_{\mathrm{CR}} \subseteq \mathrm{H}^{q_1 + q_2}_{\mathrm{CR}}$;
2. **Left unitality**: $\mathbf{1}_{\mathcal{X}} \star_{\mathrm{CR}} \alpha = \alpha$;
3. **Graded supercommutativity**: on sector classes of integral degrees $p_1, p_2$,
   $v_1 \star_{\mathrm{CR}} v_2 = (-1)^{p_1 p_2} (v_2 \star_{\mathrm{CR}} v_1)$;
4. **Frobenius pairing invariance** (under symmetric pairing $\langle x, y \rangle_{\mathrm{CR}} =
   \langle y, x \rangle_{\mathrm{CR}}$): $\langle \alpha \star_{\mathrm{CR}} \beta, \gamma
   \rangle_{\mathrm{CR}} = \langle \alpha, \beta \star_{\mathrm{CR}} \gamma \rangle_{\mathrm{CR}}$;
5. **Associativity**: $(\alpha \star_{\mathrm{CR}} \beta) \star_{\mathrm{CR}} \gamma =
   \alpha \star_{\mathrm{CR}} (\beta \star_{\mathrm{CR}} \gamma)$ for all $\alpha, \beta, \gamma$,
   together with unit-multisector vanishing $\mathrm{rk}_{\mathbb{C}} \mathcal{O}_{(1, s, I(s))}
   = 0$. -/
theorem chen_ruan_graded_frobenius_algebra {K : Type u} [Field K] {S : Type v} [Fintype S]
    [DecidableEq S] (D : OrbifoldSectorGrading.{u, v, w} K S) (F : ChenRuanFrobeniusAlgebra D) :
    (∀ {q₁ q₂ : ℚ} {α β : ChenRuanCohomology D},
      α ∈ chenRuanGradedPiece D q₁ → β ∈ chenRuanGradedPiece D q₂ →
      chenRuanProduct D F.threePt α β ∈ chenRuanGradedPiece D (q₁ + q₂)) ∧
    (∀ α : ChenRuanCohomology D, chenRuanProduct D F.threePt F.unitClass α = α) ∧
    (∀ (s₁ s₂ : S) (p₁ : Fin (2 * D.sectorDim s₁ + 1)) (p₂ : Fin (2 * D.sectorDim s₂ + 1))
      (v₁ : D.sectorCohom s₁ p₁.1) (v₂ : D.sectorCohom s₂ p₂.1),
      chenRuanProduct D F.threePt (singleSectorClass D s₁ p₁ v₁) (singleSectorClass D s₂ p₂ v₂) =
        (-1 : K) ^ (p₁.1 * p₂.1) •
          chenRuanProduct D F.threePt (singleSectorClass D s₂ p₂ v₂)
            (singleSectorClass D s₁ p₁ v₁)) ∧
    ((∀ x y : ChenRuanCohomology D, chenRuanPairing D x y = chenRuanPairing D y x) →
      ∀ α β γ : ChenRuanCohomology D,
        chenRuanPairing D (chenRuanProduct D F.threePt α β) γ =
          chenRuanPairing D α (chenRuanProduct D F.threePt β γ)) ∧
    (∀ α β γ : ChenRuanCohomology D,
      chenRuanProduct D F.threePt (chenRuanProduct D F.threePt α β) γ =
        chenRuanProduct D F.threePt α (chenRuanProduct D F.threePt β γ)) ∧
    (∀ s : S, obstructionBundleRank D.dim (D.sectorDim s)
      (D.age D.untwisted) (D.age s) (D.age (D.invSector s)) = 0) := by
  refine ⟨fun hα hβ ↦ chenRuanProduct_mem_gradedPiece D F.threePt F.threePt_deg hα hβ,
    ?_, ?_, ?_, ?_, fun s ↦ obstructionBundleRank_unit_left D s⟩
  · intro α; symm; rw [eq_chenRuanProduct_iff]; intro γ
    exact (F.threePt_unit_left α γ).symm
  · intro s₁ s₂ p₁ p₂ v₁ v₂; symm; rw [eq_chenRuanProduct_iff]; intro γ
    rw [map_smul, LinearMap.smul_apply, chenRuanProduct_pairing, smul_eq_mul,
      ← F.threePt_supercomm s₁ s₂ p₁ p₂ v₁ v₂ γ]
  · intro hsymm α β γ
    rw [chenRuanProduct_pairing, hsymm α _, chenRuanProduct_pairing, F.threePt_cyclic]
  · intro α β γ; symm; rw [eq_chenRuanProduct_iff]; intro ω; rw [chenRuanProduct_pairing]
    have hprod_ab : chenRuanProduct D F.threePt α β =
        ∑ i : F.BasisIdx, F.threePt α β (F.basisLeft i) • F.basisRight i := by
      refine (F.casimir_decomp _).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [chenRuanProduct_pairing]
    have hprod_bc : chenRuanProduct D F.threePt β γ =
        ∑ i : F.BasisIdx, F.threePt β γ (F.basisLeft i) • F.basisRight i := by
      refine (F.casimir_decomp _).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [chenRuanProduct_pairing]
    have hlhs : F.threePt (chenRuanProduct D F.threePt α β) γ ω =
        ∑ i : F.BasisIdx, F.threePt α β (F.basisLeft i) * F.threePt (F.basisRight i) γ ω := by
      conv_lhs => rw [hprod_ab]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    have hrhs : F.threePt α (chenRuanProduct D F.threePt β γ) ω =
        ∑ i : F.BasisIdx, F.threePt α (F.basisRight i) ω * F.threePt β γ (F.basisLeft i) := by
      conv_lhs => rw [hprod_bc]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hrhs, ← F.nodal_splitting α β γ ω, ← hlhs]

end FrobeniusAlgebra

end ObstructionAndProduct

end AlgebraicGeometry.Cohomology

end

/-! ### 4. Concrete Witness: Chen–Ruan Ring of the Weighted Projective Line $\mathbb{P}(1, m)$ -/

public noncomputable section

open Function Set Submodule

namespace AlgebraicGeometry.Cohomology

section WeightedP1Witness

/-- Sector cohomology $\mathbb{Q}$-subspaces of $\mathbb{P}(1, m)$ ($m \ge 2$): $\mathbb{Q}$ in
degree $p = 0$ on every sector and in degree $p = 2$ on the untwisted sector $s = 0$, and $\{0\}$
otherwise. -/
def weightedP1Subspace {m : ℕ} (s : Fin m) (p : ℕ) : Submodule ℚ ℚ where
  carrier := {x : ℚ | (p = 0 ∨ (s.1 = 0 ∧ p = 2)) ∨ x = 0}
  zero_mem' := Or.inr rfl
  add_mem' {x y} hx hy := by
    rcases hx with h | rfl
    · exact Or.inl h
    · rwa [zero_add]
  smul_mem' c {x} hx := by
    rcases hx with h | rfl
    · exact Or.inl h
    · rw [smul_zero]; exact Or.inr rfl

/-- Canonical `OrbifoldSectorGrading` of the weighted projective line $\mathbb{P}(1, m)$ ($m \ge 2$)
over $\mathbb{Q}$. -/
def weightedP1SectorGrading (m : ℕ) (hm : 2 ≤ m) : OrbifoldSectorGrading.{0, 0, 0} ℚ (Fin m) where
  dim := 1
  untwisted := ⟨0, by omega⟩
  invSector :=
    have hinv : ∀ s : Fin m, (m - (m - s.1) % m) % m = s.1 := fun ⟨k, hk⟩ ↦ by
      dsimp only []
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hsub1 : (m - k) % m = m - k := Nat.mod_eq_of_lt (by omega)
        have hsub2 : m - (m - k) = k := by omega
        rw [hsub1, hsub2, Nat.mod_eq_of_lt hk]
    { toFun := fun s ↦ ⟨(m - s.1) % m, Nat.mod_lt _ (by omega)⟩
      invFun := fun s ↦ ⟨(m - s.1) % m, Nat.mod_lt _ (by omega)⟩
      left_inv := fun s ↦ Fin.ext (hinv s)
      right_inv := fun s ↦ Fin.ext (hinv s) }
  invSector_involutive := fun ⟨k, hk⟩ ↦ by
    apply Fin.ext; dsimp only [Equiv.coe_fn_mk]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hsub1 : (m - k) % m = m - k := Nat.mod_eq_of_lt (by omega)
      have hsub2 : m - (m - k) = k := by omega
      rw [hsub1, hsub2, Nat.mod_eq_of_lt hk]
  invSector_untwisted := by apply Fin.ext; simp
  sectorDim s := if s.1 = 0 then 1 else 0
  sectorDim_le s := by split_ifs <;> omega
  sectorDim_untwisted := by simp
  sectorDim_inv := fun ⟨k, hk⟩ ↦ by
    dsimp
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hsub : (m - k) % m = m - k := Nat.mod_eq_of_lt (by omega)
      have hne : m - k ≠ 0 := by omega
      simp [hk0, hsub, hne]
  age s := (s.1 : ℚ) / (m : ℚ)
  age_nonneg s := by positivity
  age_untwisted := by simp
  age_inv_sum := fun ⟨k, hk⟩ ↦ by
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hsub : (m - k) % m = m - k := Nat.mod_eq_of_lt (by omega)
      simp only [hk0, ↓reduceIte, hsub, Nat.cast_zero, sub_zero]
      rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hk.le, div_self hm0]
  sectorCohom s p := weightedP1Subspace s p
  invPullback s p :=
    have hiff : (s.1 = 0) ↔ ((m - s.1) % m = 0) := by
      rcases s with ⟨k, hk⟩; dsimp only []
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hsub : (m - k) % m = m - k := Nat.mod_eq_of_lt (by omega)
        have hne : m - k ≠ 0 := by omega
        simp [hk0, hsub, hne]
    { toFun := fun (v : weightedP1Subspace ⟨(m - s.1) % m, Nat.mod_lt _ (by omega)⟩ p) ↦
        ⟨v.1, v.2.imp_left fun h ↦ h.imp_right fun hp ↦ ⟨hiff.mpr hp.1, hp.2⟩⟩
      invFun := fun (v : weightedP1Subspace s p) ↦
        ⟨v.1, v.2.imp_left fun h ↦ h.imp_right fun hp ↦ ⟨hiff.mp hp.1, hp.2⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  sectorPoincare s p q :=
    let c : ℚ :=
      if p + q = 2 * (if s.1 = 0 then 1 else 0) then
        if s.1 = 0 then 1 else 1 / (m : ℚ)
      else 0
    { toFun := fun v ↦
        { toFun := fun w ↦ c * v.1 * w.1
          map_add' := fun w₁ w₂ ↦ by change c * v.1 * (w₁.1 + w₂.1) = _; ring
          map_smul' := fun r w ↦ by change c * v.1 * (r * w.1) = r * (c * v.1 * w.1); ring }
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun w ↦ by
        change c * (v₁.1 + v₂.1) * w.1 = c * v₁.1 * w.1 + c * v₂.1 * w.1; ring
      map_smul' := fun r v ↦ LinearMap.ext fun w ↦ by
        change c * (r * v.1) * w.1 = r * (c * v.1 * w.1); ring }
  sectorPoincare_deg s p q hpq := LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ by
    change (if p + q = 2 * (if s.1 = 0 then 1 else 0) then _ else (0 : ℚ)) * v.1 * w.1 = 0
    simp only [hpq, ↓reduceIte, zero_mul]
  sectorPoincare_nondeg s p hp v hv := by
    apply Subtype.ext
    rcases v.2 with hactive | hv0
    · let q := 2 * (if s.1 = 0 then 1 else 0) - p
      have hq_active : q = 0 ∨ (s.1 = 0 ∧ q = 2) := by
        rcases hactive with rfl | ⟨hs0, rfl⟩
        · by_cases hs0 : s.1 = 0
          · right; exact ⟨hs0, by simp [q, hs0]⟩
          · left; simp [q, hs0]
        · left; simp [q, hs0]
      have hpq : p + q = 2 * (if s.1 = 0 then 1 else 0) := by dsimp [q]; omega
      have hc_ne : (if s.1 = 0 then (1 : ℚ) else 1 / (m : ℚ)) ≠ 0 := by
        split_ifs
        · norm_num
        · exact one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      have hval := hv ⟨1, Or.inl hq_active⟩
      change (if p + q = 2 * (if s.1 = 0 then 1 else 0) then
          (if s.1 = 0 then (1 : ℚ) else 1 / (m : ℚ)) else 0) * v.1 * 1 = 0 at hval
      simp only [hpq, ↓reduceIte, mul_one] at hval
      exact (mul_eq_zero.mp hval).resolve_left hc_ne
    · exact hv0

private theorem weightedP1_dim {m : ℕ} (hm : 2 ≤ m) :
    (weightedP1SectorGrading m hm).dim = 1 := rfl

private theorem weightedP1_sectorDim {m : ℕ} (hm : 2 ≤ m) (s : Fin m) :
    (weightedP1SectorGrading m hm).sectorDim s = if s.1 = 0 then 1 else 0 := rfl

private theorem weightedP1_age {m : ℕ} (hm : 2 ≤ m) (s : Fin m) :
    (weightedP1SectorGrading m hm).age s = (s.1 : ℚ) / (m : ℚ) := rfl

private def weightedP1Val {m : ℕ} {hm : 2 ≤ m} {s : Fin m} {n : ℕ}
    (v : (weightedP1SectorGrading m hm).sectorCohom s n) : ℚ := v.1

@[simp]
private theorem weightedP1Val_zero {m : ℕ} {hm : 2 ≤ m} {s : Fin m} {n : ℕ} :
    weightedP1Val (m := m) (hm := hm) (s := s) (n := n) 0 = 0 := rfl

@[simp]
private theorem weightedP1Val_add {m : ℕ} {hm : 2 ≤ m} {s : Fin m} {n : ℕ}
    (v w : (weightedP1SectorGrading m hm).sectorCohom s n) :
    weightedP1Val (v + w) = weightedP1Val v + weightedP1Val w := rfl

@[simp]
private theorem weightedP1Val_smul {m : ℕ} {hm : 2 ≤ m} {s : Fin m} {n : ℕ}
    (c : ℚ) (v : (weightedP1SectorGrading m hm).sectorCohom s n) :
    weightedP1Val (c • v) = c * weightedP1Val v := rfl

private theorem weightedP1Val_sum {m : ℕ} {hm : 2 ≤ m} {ι : Type*} (t : Finset ι)
    (g : ι → ChenRuanCohomology (weightedP1SectorGrading m hm))
    (s : Fin m) (p : Fin (2 * (weightedP1SectorGrading m hm).sectorDim s + 1)) :
    weightedP1Val ((∑ i ∈ t, g i) s p) = ∑ i ∈ t, weightedP1Val (g i s p) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp only [Finset.sum_insert ha, Pi.add_apply, weightedP1Val_add, ih]

private theorem weightedP1Val_ext {m : ℕ} {hm : 2 ≤ m} {s : Fin m} {n : ℕ}
    {v w : (weightedP1SectorGrading m hm).sectorCohom s n}
    (h : weightedP1Val v = weightedP1Val w) : v = w := Subtype.ext h

private def weightedP1Elem {m : ℕ} (hm : 2 ≤ m) (s : Fin m) (n : ℕ)
    (c : ℚ) (h : (n = 0 ∨ (s.1 = 0 ∧ n = 2)) ∨ c = 0) :
    (weightedP1SectorGrading m hm).sectorCohom s n := ⟨c, h⟩

@[simp]
private theorem weightedP1Val_elem {m : ℕ} (hm : 2 ≤ m) (s : Fin m) (n : ℕ)
    (c : ℚ) (h : (n = 0 ∨ (s.1 = 0 ∧ n = 2)) ∨ c = 0) :
    weightedP1Val (weightedP1Elem hm s n c h) = c := rfl

private theorem weightedP1_single_val {m : ℕ} (hm : 2 ≤ m)
    (s s' : Fin m) (p : Fin (2 * (weightedP1SectorGrading m hm).sectorDim s + 1))
    (p' : Fin (2 * (weightedP1SectorGrading m hm).sectorDim s' + 1))
    (v : (weightedP1SectorGrading m hm).sectorCohom s p.1) :
    weightedP1Val (singleSectorClass (weightedP1SectorGrading m hm) s p v s' p') =
      if s' = s ∧ p'.1 = p.1 then weightedP1Val v else 0 := by
  by_cases hs : s' = s
  · subst hs
    by_cases hp : p'.1 = p.1
    · obtain rfl : p' = p := Fin.ext hp; simp
    · simp [hp, show p' ≠ p from fun h ↦ hp (congrArg Fin.val h)]
  · simp [hs]

/-- Geometric basis vectors $\mathbf{e}_0 = \mathbf{1}_{\mathbb{P}(1, m)}$,
$\mathbf{e}_k = \mathbf{1}_{k/m}$ ($1 \le k < m$), and $\mathbf{e}_m = [\mathrm{pt}]$ of
$\mathrm{H}^\bullet_{\mathrm{CR}}(\mathbb{P}(1, m); \mathbb{Q})$. -/
def weightedP1BasisVec {m : ℕ} (hm : 2 ≤ m) (idx : Fin (m + 1)) :
    ChenRuanCohomology (weightedP1SectorGrading m hm) :=
  if hlt : idx.1 < m then
    singleSectorClass (weightedP1SectorGrading m hm) ⟨idx.1, hlt⟩
      ⟨0, Nat.zero_lt_succ _⟩ (weightedP1Elem hm _ 0 1 (Or.inl (Or.inl rfl)))
  else
    singleSectorClass (weightedP1SectorGrading m hm) ⟨0, by omega⟩
      ⟨2, by rw [weightedP1_sectorDim]; simp⟩
      (weightedP1Elem hm _ 2 1 (Or.inl (Or.inr ⟨rfl, rfl⟩)))

/-- Rescaled polynomial basis $\mathbf{u}_k = \mathbf{e}_k$ ($0 \le k < m$) and
$\mathbf{u}_m = \frac{1}{m}[\mathrm{pt}]$ in which $\mathbf{u}_a \star_{\mathrm{CR}} \mathbf{u}_b
= \mathbf{u}_{a+b}$ ($a + b \le m$) and $\langle \mathbf{u}_a, \mathbf{u}_b \rangle_{\mathrm{CR}}
= \frac{1}{m} \delta_{a+b, m}$. -/
def weightedP1RescaledBasisVec {m : ℕ} (hm : 2 ≤ m) (idx : Fin (m + 1)) :
    ChenRuanCohomology (weightedP1SectorGrading m hm) :=
  if hlt : idx.1 < m then
    singleSectorClass (weightedP1SectorGrading m hm) ⟨idx.1, hlt⟩
      ⟨0, Nat.zero_lt_succ _⟩ (weightedP1Elem hm _ 0 1 (Or.inl (Or.inl rfl)))
  else
    singleSectorClass (weightedP1SectorGrading m hm) ⟨0, by omega⟩
      ⟨2, by rw [weightedP1_sectorDim]; simp⟩
      (weightedP1Elem hm _ 2 (1 / (m : ℚ)) (Or.inl (Or.inr ⟨rfl, rfl⟩)))

private theorem weightedP1RescaledBasisVec_eq_basisVec {m : ℕ} (hm : 2 ≤ m) (idx : Fin (m + 1)) :
    weightedP1RescaledBasisVec hm idx =
      if idx.1 < m then weightedP1BasisVec hm idx
      else (1 / (m : ℚ)) • weightedP1BasisVec hm idx := by
  unfold weightedP1RescaledBasisVec weightedP1BasisVec
  by_cases hlt : idx.1 < m
  · simp only [hlt, ↓reduceDIte, ↓reduceIte]
  · simp only [hlt, ↓reduceDIte, ↓reduceIte]; rw [← map_smul]
    congr 1; apply weightedP1Val_ext; simp

private theorem weightedP1Rescaled_val {m : ℕ} (hm : 2 ≤ m) (idx : Fin (m + 1))
    (s : Fin m) (p : Fin (2 * (weightedP1SectorGrading m hm).sectorDim s + 1)) :
    weightedP1Val (weightedP1RescaledBasisVec hm idx s p) =
      if idx.1 < m then
        (if s.1 = idx.1 ∧ p.1 = 0 then 1 else 0)
      else
        (if s.1 = 0 ∧ p.1 = 2 then 1 / (m : ℚ) else 0) := by
  unfold weightedP1RescaledBasisVec
  by_cases hlt : idx.1 < m
  · simp only [hlt, ↓reduceDIte, ↓reduceIte]
    rw [weightedP1_single_val, weightedP1Val_elem]
    have hiff : (s = ⟨idx.1, hlt⟩) ↔ (s.1 = idx.1) := Fin.ext_iff
    simp only [hiff]
  · simp only [hlt, ↓reduceDIte, ↓reduceIte]
    rw [weightedP1_single_val, weightedP1Val_elem]
    have hiff : (s = ⟨0, by omega⟩) ↔ (s.1 = 0) := Fin.ext_iff
    simp only [hiff]

/-- Linear coordinate equivalence $\mathrm{H}^\bullet_{\mathrm{CR}}(\mathbb{P}(1, m); \mathbb{Q})
\xrightarrow{\sim} (\mathrm{Fin}(m + 1) \to \mathbb{Q})$ in the rescaled basis
`weightedP1RescaledBasisVec`. -/
def weightedP1CoordEquiv {m : ℕ} (hm : 2 ≤ m) :
    ChenRuanCohomology (weightedP1SectorGrading m hm) ≃ₗ[ℚ] (Fin (m + 1) → ℚ) where
  toFun α idx :=
    if hlt : idx.1 < m then
      weightedP1Val (α ⟨idx.1, hlt⟩ ⟨0, Nat.zero_lt_succ _⟩)
    else
      (m : ℚ) * weightedP1Val (α ⟨0, by omega⟩ ⟨2, by rw [weightedP1_sectorDim]; simp⟩)
  map_add' α β := by
    funext idx; by_cases hlt : idx.1 < m
    · simp only [hlt, ↓reduceDIte, Pi.add_apply]; rfl
    · simp only [hlt, ↓reduceDIte, Pi.add_apply, weightedP1Val_add]; ring
  map_smul' c α := by
    funext idx; by_cases hlt : idx.1 < m
    · simp only [hlt, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply]; rfl
    · simp only [hlt, ↓reduceDIte, Pi.smul_apply, weightedP1Val_smul, RingHom.id_apply]; ring
  invFun f := ∑ idx : Fin (m + 1), f idx • weightedP1RescaledBasisVec hm idx
  left_inv α := by
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h0_lt : 0 < m := by omega
    funext s p; apply weightedP1Val_ext; dsimp only []
    rw [weightedP1Val_sum]
    simp only [Pi.smul_apply, weightedP1Val_smul, weightedP1Rescaled_val]
    by_cases hactive : p.1 = 0 ∨ (s.1 = 0 ∧ p.1 = 2)
    · rcases hactive with hp0 | ⟨hs0, hp2⟩
      · rw [Finset.sum_eq_single (⟨s.1, Nat.lt_succ_of_lt s.2⟩ : Fin (m + 1))]
        · simp only [s.2, ↓reduceDIte, ↓reduceIte, hp0, and_self, mul_one]
          rw [show p = ⟨0, Nat.zero_lt_succ _⟩ from Fin.ext hp0]
        · rintro ⟨j, hj⟩ _ hne
          by_cases hj_lt : j < m
          · simp [hj_lt, show s.1 ≠ j from fun h ↦ hne (Fin.ext h.symm)]
          · simp [hj_lt, hp0]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [Finset.sum_eq_single (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1))]
        · have hmlt : ¬ m < m := Nat.lt_irrefl m
          simp only [hmlt, ↓reduceDIte, ↓reduceIte, hs0, hp2, and_self]
          have hs_eq : s = ⟨0, h0_lt⟩ := Fin.ext hs0
          subst hs_eq
          have hp_eq : p = ⟨2, by rw [weightedP1_sectorDim]; simp⟩ := Fin.ext hp2
          subst hp_eq
          field_simp [hm0]
        · rintro ⟨j, hj⟩ _ hne
          have hj_lt : j < m := by have : j ≠ m := fun h ↦ hne (Fin.ext h); omega
          simp [hj_lt, hp2]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have hzero : weightedP1Val (α s p) = 0 := (α s p).2.resolve_left hactive
      rw [hzero]
      refine Finset.sum_eq_zero fun ⟨j, hj⟩ _ ↦ ?_
      have hp0 : p.1 ≠ 0 := fun h ↦ hactive (Or.inl h)
      have hnot2 : ¬ (s.1 = 0 ∧ p.1 = 2) := fun h ↦ hactive (Or.inr h)
      by_cases hj_lt : j < m <;> simp [hj_lt, hp0, hnot2]
  right_inv f := by
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    funext ⟨b, hb⟩
    by_cases hblt : b < m
    · dsimp only []; simp only [hblt, ↓reduceDIte]
      rw [weightedP1Val_sum]
      simp only [Pi.smul_apply, weightedP1Val_smul, weightedP1Rescaled_val]
      rw [Finset.sum_eq_single (⟨b, hb⟩ : Fin (m + 1))]
      · simp [hblt]
      · rintro ⟨j, hj⟩ _ hne
        by_cases hj_lt : j < m
        · simp [hj_lt, show b ≠ j from fun h ↦ hne (Fin.ext h.symm)]
        · simp [hj_lt]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have hbm : b = m := by omega
      subst b
      dsimp only []; simp only [hblt, ↓reduceDIte]
      rw [weightedP1Val_sum]
      simp only [Pi.smul_apply, weightedP1Val_smul, weightedP1Rescaled_val, Finset.mul_sum]
      rw [Finset.sum_eq_single (⟨m, hb⟩ : Fin (m + 1))]
      · simp only [hblt, ↓reduceIte, and_self]; field_simp [hm0]
      · rintro ⟨j, hj⟩ _ hne
        have hj_lt : j < m := by have : j ≠ m := fun h ↦ hne (Fin.ext h); omega
        simp [hj_lt]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem weightedP1CoordEquiv_rescaledBasis {m : ℕ} (hm : 2 ≤ m) (a b : Fin (m + 1)) :
    weightedP1CoordEquiv hm (weightedP1RescaledBasisVec hm a) b = if a = b then 1 else 0 := by
  let e : Fin (m + 1) → ℚ := fun idx ↦ if idx = a then 1 else 0
  have heq : weightedP1RescaledBasisVec hm a = (weightedP1CoordEquiv hm).symm e := by
    change _ = ∑ idx : Fin (m + 1), e idx • weightedP1RescaledBasisVec hm idx
    rw [Finset.sum_eq_single a]
    · simp [e]
    · intro idx _ hne; simp [e, hne]
    · intro hmem; exact absurd (Finset.mem_univ a) hmem
  rw [heq, LinearEquiv.apply_symm_apply]
  dsimp [e]
  by_cases hab : a = b
  · subst hab; simp
  · simp [Ne.symm hab, hab]

private theorem chenRuanPairing_rescaledBasis {m : ℕ} (hm : 2 ≤ m) (a b : Fin (m + 1)) :
    chenRuanPairing (weightedP1SectorGrading m hm)
        (weightedP1RescaledBasisVec hm a) (weightedP1RescaledBasisVec hm b) =
      if a.1 + b.1 = m then 1 / (m : ℚ) else 0 := by
  let D := weightedP1SectorGrading m hm
  change ∑ s : Fin m, ∑ p : Fin (2 * D.sectorDim s + 1),
      ∑ q : Fin (2 * D.sectorDim (D.invSector s) + 1),
        (if p.1 + q.1 = 2 * (if s.1 = 0 then 1 else 0) then
          if s.1 = 0 then (1 : ℚ) else 1 / (m : ℚ) else 0) *
        weightedP1Val (weightedP1RescaledBasisVec hm a s p) *
        weightedP1Val (weightedP1RescaledBasisVec hm b (D.invSector s) q) = _
  simp only [weightedP1Rescaled_val]
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; dsimp only []
  by_cases halt : a < m
  · simp only [halt, ↓reduceIte]; rw [Finset.sum_eq_single ⟨a, halt⟩]
    · rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ _⟩]
      · by_cases hblt : b < m
        · simp only [hblt, ↓reduceIte]; rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ _⟩]
          · dsimp [D, weightedP1SectorGrading]
            by_cases ha0 : a = 0
            · subst a; simp [show b ≠ m by omega]
            · have hsub : (m - a) % m = m - a := Nat.mod_eq_of_lt (by omega)
              have hiff : (m - a = b) ↔ (a + b = m) := by omega
              simp [ha0, hsub, hiff]
          · intro q _ hq; simp [show q.1 ≠ 0 from fun h ↦ hq (Fin.ext h)]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · have hbm : b = m := by omega
          subst b; simp only [hblt, ↓reduceIte]
          by_cases ha0 : a = 0
          · subst a
            have hinv0 : D.invSector ⟨0, halt⟩ = ⟨0, halt⟩ := by
              apply Fin.ext; simp [D, weightedP1SectorGrading]
            rw [Finset.sum_eq_single ⟨2, by rw [hinv0, weightedP1_sectorDim]; simp⟩]
            · simp [hinv0]
            · intro q _ hq; simp [show q.1 ≠ 2 from fun h ↦ hq (Fin.ext h)]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · have hsum_ne : a + m ≠ m := by omega
            simp only [hsum_ne, ↓reduceIte]; refine Finset.sum_eq_zero fun q _ ↦ ?_
            have hinv_ne : (D.invSector ⟨a, halt⟩).1 ≠ 0 := by
              dsimp [D, weightedP1SectorGrading]; rw [Nat.mod_eq_of_lt (by omega)]; omega
            simp [hinv_ne]
      · intro p _ hp; refine Finset.sum_eq_zero fun q _ ↦ ?_
        simp [show p.1 ≠ 0 from fun h ↦ hp (Fin.ext h)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro s _ hs; refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      simp [show s.1 ≠ a from fun h ↦ hs (Fin.ext h)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · have ham : a = m := by omega
    subst a; simp only [halt, ↓reduceIte]
    have h0_lt : 0 < m := by omega
    have hinv0 : D.invSector ⟨0, h0_lt⟩ = ⟨0, h0_lt⟩ := by
      apply Fin.ext; simp [D, weightedP1SectorGrading]
    rw [Finset.sum_eq_single ⟨0, h0_lt⟩]
    · rw [Finset.sum_eq_single ⟨2, by rw [weightedP1_sectorDim]; simp⟩]
      · by_cases hblt : b < m
        · simp only [hblt, ↓reduceIte]; rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ _⟩]
          · rw [hinv0]
            by_cases hb0 : b = 0
            · subst b; simp
            · have h0b : 0 ≠ b := fun h ↦ hb0 h.symm
              simp [hb0, h0b]
          · intro q _ hq; simp [show q.1 ≠ 0 from fun h ↦ hq (Fin.ext h)]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · have hsum_ne : m + b ≠ m := by omega
          simp only [hblt, hsum_ne, ↓reduceIte]; refine Finset.sum_eq_zero fun q _ ↦ ?_
          by_cases hq2 : q.1 = 2 <;> simp [hq2]
      · intro p _ hp; refine Finset.sum_eq_zero fun q _ ↦ ?_
        simp [show p.1 ≠ 2 from fun h ↦ hp (Fin.ext h)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro s _ hs; refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      simp [show s.1 ≠ 0 from fun h ↦ hs (Fin.ext h)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Three-pointed genus-zero obstruction-bundle correlator on $\mathbb{P}(1, m)$ ($m \ge 2$). -/
def weightedP1ThreePt (m : ℕ) (hm : 2 ≤ m) :
    ChenRuanCohomology (weightedP1SectorGrading m hm) →ₗ[ℚ]
      ChenRuanCohomology (weightedP1SectorGrading m hm) →ₗ[ℚ]
      ChenRuanCohomology (weightedP1SectorGrading m hm) →ₗ[ℚ] ℚ where
  toFun α :=
    { toFun := fun β ↦
        { toFun := fun γ ↦
            ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ k : Fin (m + 1),
              weightedP1CoordEquiv hm α i * weightedP1CoordEquiv hm β j *
                weightedP1CoordEquiv hm γ k * (if i.1 + j.1 + k.1 = m then 1 / (m : ℚ) else 0)
          map_add' := fun γ₁ γ₂ ↦ by
            simp only [map_add, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
          map_smul' := fun r γ ↦ by
            simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun k _ ↦ by ring }
      map_add' := fun β₁ β₂ ↦ LinearMap.ext fun γ ↦ by
        dsimp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [map_add, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r β ↦ LinearMap.ext fun γ ↦ by
        dsimp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ by ring }
  map_add' α₁ α₂ := LinearMap.ext fun β ↦ LinearMap.ext fun γ ↦ by
    dsimp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r α := LinearMap.ext fun β ↦ LinearMap.ext fun γ ↦ by
    dsimp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring

private theorem weightedP1ThreePt_rescaledBasis {m : ℕ} (hm : 2 ≤ m)
    (a b c : Fin (m + 1)) :
    weightedP1ThreePt m hm (weightedP1RescaledBasisVec hm a)
        (weightedP1RescaledBasisVec hm b) (weightedP1RescaledBasisVec hm c) =
      if a.1 + b.1 + c.1 = m then 1 / (m : ℚ) else 0 := by
  dsimp [weightedP1ThreePt]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single c]
      · simp [weightedP1CoordEquiv_rescaledBasis]
      · intro k _ hk; simp [weightedP1CoordEquiv_rescaledBasis, hk.symm]
      · intro hmem; exact absurd (Finset.mem_univ c) hmem
    · intro j _ hj
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [weightedP1CoordEquiv_rescaledBasis, hj.symm]
    · intro hmem; exact absurd (Finset.mem_univ b) hmem
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    simp [weightedP1CoordEquiv_rescaledBasis, hi.symm]
  · intro hmem; exact absurd (Finset.mem_univ a) hmem

private theorem weightedP1CoordEquiv_mem_deg {m : ℕ} (hm : 2 ≤ m) {q : ℚ}
    {α : ChenRuanCohomology (weightedP1SectorGrading m hm)}
    (hα : α ∈ chenRuanGradedPiece (weightedP1SectorGrading m hm) q)
    (idx : Fin (m + 1)) (hne : weightedP1CoordEquiv hm α idx ≠ 0) :
    2 * (idx.1 : ℚ) / (m : ℚ) = q := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change (if hlt : idx.1 < m then weightedP1Val (α ⟨idx.1, hlt⟩ ⟨0, Nat.zero_lt_succ _⟩)
    else (m : ℚ) * weightedP1Val (α ⟨0, by omega⟩ ⟨2, by rw [weightedP1_sectorDim]; simp⟩)) ≠ 0
      at hne
  by_cases hlt : idx.1 < m
  · simp only [hlt, ↓reduceDIte] at hne
    have hdeg := hα ⟨idx.1, hlt⟩ ⟨0, Nat.zero_lt_succ _⟩ fun hz ↦
      hne (congrArg weightedP1Val hz)
    rw [← hdeg, chenRuanDeg, weightedP1_age]; dsimp; ring
  · simp only [hlt, ↓reduceDIte] at hne
    have hidxm : idx.1 = m := by omega
    have hdeg := hα ⟨0, by omega⟩ ⟨2, by rw [weightedP1_sectorDim]; simp⟩ fun hz ↦
      hne (by rw [congrArg weightedP1Val hz, weightedP1Val_zero, mul_zero])
    rw [hidxm, mul_div_cancel_right₀ 2 hm0, ← hdeg, chenRuanDeg, weightedP1_age]; dsimp; ring

/-- Canonical `ChenRuanFrobeniusAlgebra` on the weighted projective line $\mathbb{P}(1, m)$
($m \ge 2$). -/
def weightedP1FrobeniusAlgebra (m : ℕ) (hm : 2 ≤ m) :
    ChenRuanFrobeniusAlgebra (weightedP1SectorGrading m hm) where
  unitClass := weightedP1RescaledBasisVec hm 0
  unitClass_mem_zero := by
    have h0_lt : (0 : ℕ) < m := by omega
    have hmem := singleSectorClass_mem_gradedPiece (weightedP1SectorGrading m hm) ⟨0, h0_lt⟩
      ⟨0, Nat.zero_lt_succ _⟩ (weightedP1Elem hm _ 0 1 (Or.inl (Or.inl rfl)))
    have hdeg0 : chenRuanDeg (weightedP1SectorGrading m hm) ⟨0, h0_lt⟩ 0 = 0 := by
      rw [chenRuanDeg, weightedP1_age]; dsimp; ring
    rw [hdeg0] at hmem
    unfold weightedP1RescaledBasisVec
    simp only [Fin.val_zero, h0_lt, ↓reduceDIte]
    exact hmem
  threePt := weightedP1ThreePt m hm
  threePt_deg {q₁ q₂ q₃ α β γ} hα hβ hγ hdeg := by
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [weightedP1ThreePt]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hi0 : weightedP1CoordEquiv hm α i = 0
    · simp [hi0]
    · by_cases hj0 : weightedP1CoordEquiv hm β j = 0
      · simp [hj0]
      · by_cases hk0 : weightedP1CoordEquiv hm γ k = 0
        · simp [hk0]
        · have hdi := weightedP1CoordEquiv_mem_deg hm hα i hi0
          have hdj := weightedP1CoordEquiv_mem_deg hm hβ j hj0
          have hdk := weightedP1CoordEquiv_mem_deg hm hγ k hk0
          have hijk : i.1 + j.1 + k.1 ≠ m := by
            intro heq; apply hdeg
            rw [← hdi, ← hdj, ← hdk, weightedP1_dim]
            have hcast : ((i.1 : ℚ) + (j.1 : ℚ) + (k.1 : ℚ)) = (m : ℚ) := by exact_mod_cast heq
            calc
              2 * (i.1 : ℚ) / (m : ℚ) + 2 * (j.1 : ℚ) / (m : ℚ) + 2 * (k.1 : ℚ) / (m : ℚ)
                = 2 * ((i.1 : ℚ) + (j.1 : ℚ) + (k.1 : ℚ)) / (m : ℚ) := by ring
              _ = 2 * (m : ℚ) / (m : ℚ) := by rw [hcast]
              _ = 2 * ((1 : ℕ) : ℚ) := by simp [hm0]
          simp [hijk]
  threePt_unit_left α β := by
    dsimp [weightedP1ThreePt]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · have hc0 : weightedP1CoordEquiv hm (weightedP1RescaledBasisVec hm 0) 0 = 1 := by
        rw [weightedP1CoordEquiv_rescaledBasis]; simp
      rw [hc0]
      have hα := (weightedP1CoordEquiv hm).symm_apply_apply α
      have hβ := (weightedP1CoordEquiv hm).symm_apply_apply β
      conv_rhs => rw [← hα, ← hβ]
      change _ = chenRuanPairing (weightedP1SectorGrading m hm)
        (∑ j : Fin (m + 1), weightedP1CoordEquiv hm α j • weightedP1RescaledBasisVec hm j)
        (∑ k : Fin (m + 1), weightedP1CoordEquiv hm β k • weightedP1RescaledBasisVec hm k)
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Fin.val_zero, zero_add, one_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [chenRuanPairing_rescaledBasis]; ring
    · intro i _ hi
      have hci : weightedP1CoordEquiv hm (weightedP1RescaledBasisVec hm 0) i = 0 := by
        rw [weightedP1CoordEquiv_rescaledBasis]; simp [hi.symm]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hci]; ring
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  threePt_cyclic α β γ := by
    dsimp [weightedP1ThreePt]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff : (i.1 + j.1 + k.1 = m) ↔ (j.1 + k.1 + i.1 = m) := by omega
    by_cases hsum : j.1 + k.1 + i.1 = m
    · simp only [hsum, hiff.mpr hsum, ↓reduceIte]; ring
    · simp only [hsum, mt hiff.mp hsum, ↓reduceIte, mul_zero]
  threePt_supercomm s₁ s₂ p₁ p₂ v₁ v₂ γ := by
    have hcomm : ∀ x y : ChenRuanCohomology (weightedP1SectorGrading m hm),
        weightedP1ThreePt m hm x y γ = weightedP1ThreePt m hm y x γ := fun x y ↦ by
      dsimp [weightedP1ThreePt]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun k _ ↦ ?_
      have hiff : (i.1 + j.1 + k.1 = m) ↔ (j.1 + i.1 + k.1 = m) := by omega
      by_cases hsum : j.1 + i.1 + k.1 = m
      · simp only [hsum, hiff.mpr hsum, ↓reduceIte]; ring
      · simp only [hsum, mt hiff.mp hsum, ↓reduceIte, mul_zero]
    rcases v₁.2 with (hp0 | ⟨_, hp2⟩) | hv0
    · rw [Even.neg_one_pow ((hp0 ▸ Even.zero).mul_right p₂.1), one_mul, hcomm]
    · rw [Even.neg_one_pow ((hp2 ▸ even_two).mul_right p₂.1), one_mul, hcomm]
    · have hv_eq : v₁ = 0 := Subtype.ext hv0
      rw [hv_eq, map_zero]; simp
  BasisIdx := Fin (m + 1)
  basisLeft idx := weightedP1RescaledBasisVec hm ⟨m - idx.1, by omega⟩
  basisRight idx := (m : ℚ) • weightedP1RescaledBasisVec hm idx
  casimir_decomp α := by
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    apply (weightedP1CoordEquiv hm).injective
    funext b
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      weightedP1CoordEquiv_rescaledBasis]
    rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte, mul_one]
      have hα := (weightedP1CoordEquiv hm).symm_apply_apply α
      conv_lhs => rw [← hα]
      change chenRuanPairing (weightedP1SectorGrading m hm)
          (∑ a : Fin (m + 1), weightedP1CoordEquiv hm α a • weightedP1RescaledBasisVec hm a)
          (weightedP1RescaledBasisVec hm ⟨m - b.1, by omega⟩) * (m : ℚ) = _
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single b]
      · rw [chenRuanPairing_rescaledBasis]
        have hsum : b.1 + (m - b.1) = m := by omega
        simp only [hsum, ↓reduceIte]; field_simp [hm0]
      · intro a _ ha
        rw [chenRuanPairing_rescaledBasis]
        have hne : a.1 + (m - b.1) ≠ m := fun heq ↦ ha (Fin.ext (by omega))
        simp only [hne, ↓reduceIte, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ b) hmem
    · intro idx _ hidx; simp [hidx]
    · intro hmem; exact absurd (Finset.mem_univ b) hmem
  nodal_splitting α β γ ω := by
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hchan : ∀ x y z w : ChenRuanCohomology (weightedP1SectorGrading m hm),
        (∑ idx : Fin (m + 1),
          weightedP1ThreePt m hm x y (weightedP1RescaledBasisVec hm ⟨m - idx.1, by omega⟩) *
            weightedP1ThreePt m hm ((m : ℚ) • weightedP1RescaledBasisVec hm idx) z w) =
        ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), ∑ c : Fin (m + 1), ∑ d : Fin (m + 1),
          weightedP1CoordEquiv hm x a * weightedP1CoordEquiv hm y b *
            weightedP1CoordEquiv hm z c * weightedP1CoordEquiv hm w d *
            (if a.1 + b.1 + c.1 + d.1 = m then 1 / (m : ℚ) else 0) := by
      intro x y z w
      have hterm : ∀ idx : Fin (m + 1),
          weightedP1ThreePt m hm x y (weightedP1RescaledBasisVec hm ⟨m - idx.1, by omega⟩) *
            weightedP1ThreePt m hm ((m : ℚ) • weightedP1RescaledBasisVec hm idx) z w =
          ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), ∑ c : Fin (m + 1), ∑ d : Fin (m + 1),
            weightedP1CoordEquiv hm x a * weightedP1CoordEquiv hm y b *
              weightedP1CoordEquiv hm z c * weightedP1CoordEquiv hm w d *
              ((if a.1 + b.1 + (m - idx.1) = m then 1 / (m : ℚ) else 0) *
                ((m : ℚ) * (if idx.1 + c.1 + d.1 = m then 1 / (m : ℚ) else 0))) := by
        intro idx
        rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
        dsimp [weightedP1ThreePt]
        have h1 : (∑ a : Fin (m + 1), ∑ b : Fin (m + 1), ∑ k : Fin (m + 1),
            weightedP1CoordEquiv hm x a * weightedP1CoordEquiv hm y b *
              weightedP1CoordEquiv hm (weightedP1RescaledBasisVec hm ⟨m - idx.1, by omega⟩) k *
              (if a.1 + b.1 + k.1 = m then 1 / (m : ℚ) else 0)) =
            ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
              weightedP1CoordEquiv hm x a * weightedP1CoordEquiv hm y b *
                (if a.1 + b.1 + (m - idx.1) = m then 1 / (m : ℚ) else 0) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_eq_single ⟨m - idx.1, by omega⟩]
          · simp [weightedP1CoordEquiv_rescaledBasis]
          · intro k _ hk; simp [weightedP1CoordEquiv_rescaledBasis, hk.symm]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have h2 : (∑ i : Fin (m + 1), ∑ c : Fin (m + 1), ∑ d : Fin (m + 1),
            weightedP1CoordEquiv hm (weightedP1RescaledBasisVec hm idx) i *
              weightedP1CoordEquiv hm z c * weightedP1CoordEquiv hm w d *
              (if i.1 + c.1 + d.1 = m then 1 / (m : ℚ) else 0)) =
            ∑ c : Fin (m + 1), ∑ d : Fin (m + 1),
              weightedP1CoordEquiv hm z c * weightedP1CoordEquiv hm w d *
                (if idx.1 + c.1 + d.1 = m then 1 / (m : ℚ) else 0) := by
          rw [Finset.sum_eq_single idx]
          · simp [weightedP1CoordEquiv_rescaledBasis]
          · intro i _ hi
            refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
            simp [weightedP1CoordEquiv_rescaledBasis, hi.symm]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [h1, h2]; simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
      simp_rw [hterm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← Finset.mul_sum]; congr 1
      by_cases hab : a.1 + b.1 ≤ m
      · rw [Finset.sum_eq_single ⟨a.1 + b.1, by omega⟩]
        · have h1 : a.1 + b.1 + (m - (a.1 + b.1)) = m := by omega
          have hiff : ((a.1 + b.1) + c.1 + d.1 = m) ↔ (a.1 + b.1 + c.1 + d.1 = m) := by omega
          dsimp only []
          simp only [h1, ↓reduceIte]
          rw [ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)]
          by_cases habcd : a.1 + b.1 + c.1 + d.1 = m
          · simp only [habcd, ↓reduceIte]; field_simp [hm0]
          · simp [habcd]
        · intro idx _ hidx
          have hne : a.1 + b.1 + (m - idx.1) ≠ m := fun heq ↦ hidx (Fin.ext (by dsimp; omega))
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · have habcd : a.1 + b.1 + c.1 + d.1 ≠ m := by omega
        simp only [habcd, ↓reduceIte]
        refine Finset.sum_eq_zero fun idx _ ↦ ?_
        have hne : a.1 + b.1 + (m - idx.1) ≠ m := by omega
        simp [hne]
    have hcyc : ∀ x y z : ChenRuanCohomology (weightedP1SectorGrading m hm),
        weightedP1ThreePt m hm x y z = weightedP1ThreePt m hm y z x := fun x y z ↦ by
      dsimp [weightedP1ThreePt]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hiff : (i.1 + j.1 + k.1 = m) ↔ (j.1 + k.1 + i.1 = m) := by omega
      by_cases hsum : j.1 + k.1 + i.1 = m
      · simp only [hsum, hiff.mpr hsum, ↓reduceIte]; ring
      · simp only [hsum, mt hiff.mp hsum, ↓reduceIte, mul_zero]
    have hrhs_eq : (∑ idx : Fin (m + 1),
        weightedP1ThreePt m hm α ((m : ℚ) • weightedP1RescaledBasisVec hm idx) ω *
          weightedP1ThreePt m hm β γ (weightedP1RescaledBasisVec hm ⟨m - idx.1, by omega⟩)) =
        ∑ idx : Fin (m + 1),
          weightedP1ThreePt m hm β γ (weightedP1RescaledBasisVec hm ⟨m - idx.1, by omega⟩) *
            weightedP1ThreePt m hm ((m : ℚ) • weightedP1RescaledBasisVec hm idx) ω α := by
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [hcyc α _ ω, mul_comm]
    rw [hchan α β γ ω, hrhs_eq, hchan β γ ω α]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have hiff : (a.1 + b.1 + c.1 + d.1 = m) ↔ (b.1 + c.1 + d.1 + a.1 = m) := by omega
    by_cases hsum : b.1 + c.1 + d.1 + a.1 = m
    · simp only [hsum, hiff.mpr hsum, ↓reduceIte]; ring
    · simp only [hsum, mt hiff.mp hsum, ↓reduceIte, mul_zero]

private theorem weightedP1_mul_rescaled {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : k < m) :
    chenRuanProduct (weightedP1SectorGrading m hm) (weightedP1ThreePt m hm)
        (weightedP1RescaledBasisVec hm ⟨1, by omega⟩)
        (weightedP1RescaledBasisVec hm ⟨k, by omega⟩) =
      weightedP1RescaledBasisVec hm ⟨k + 1, by omega⟩ := by
  symm; rw [eq_chenRuanProduct_iff]; intro γ
  have hγ := (weightedP1CoordEquiv hm).symm_apply_apply γ
  conv_lhs => rw [← hγ]
  conv_rhs => rw [← hγ]
  change chenRuanPairing _ _
      (∑ c : Fin (m + 1), weightedP1CoordEquiv hm γ c • weightedP1RescaledBasisVec hm c) =
    weightedP1ThreePt m hm _ _
      (∑ c : Fin (m + 1), weightedP1CoordEquiv hm γ c • weightedP1RescaledBasisVec hm c)
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  congr 1
  rw [chenRuanPairing_rescaledBasis, weightedP1ThreePt_rescaledBasis]
  have hiff : (k + 1 + c.1 = m) ↔ (1 + k + c.1 = m) := by omega
  dsimp only []; simp only [hiff]

/-- **Non-Degenerate Concrete Witness: Chen–Ruan Cohomology Ring of $\mathbb{P}(1, m)$**
(Chen–Ruan 2004): for every $m \ge 2$, the Chen–Ruan orbifold cohomology
$\mathrm{H}^\bullet_{\mathrm{CR}}(\mathbb{P}(1, m); \mathbb{Q})$ has dimension $m + 1$, its lowest
twisted generator $\mathbf{1}_{1/m}$ has rational degree $2 / m$, and its iterated Chen–Ruan powers
satisfy $\mathbf{1}_{1/m}^{\star k} = \mathbf{1}_{k/m}$ for every $1 \le k \le m - 1$ and
$\mathbf{1}_{1/m}^{\star m} = \frac{1}{m}[\mathrm{pt}] \in \mathrm{H}^2(\mathbb{P}(1, m))$. -/
theorem chen_ruan_weighted_p1_witness {m : ℕ} (hm : 2 ≤ m) :
    Module.finrank ℚ (ChenRuanCohomology (weightedP1SectorGrading m hm)) = m + 1 ∧
    weightedP1BasisVec hm ⟨1, by omega⟩ ∈
      chenRuanGradedPiece (weightedP1SectorGrading m hm) (2 / (m : ℚ)) ∧
    (∀ (k : ℕ) (_ : 1 ≤ k) (hk : k < m),
      chenRuanPow (weightedP1FrobeniusAlgebra m hm) (weightedP1BasisVec hm ⟨1, by omega⟩) k =
        weightedP1BasisVec hm ⟨k, Nat.lt_succ_of_lt hk⟩) ∧
    chenRuanPow (weightedP1FrobeniusAlgebra m hm) (weightedP1BasisVec hm ⟨1, by omega⟩) m =
      (1 / (m : ℚ)) • weightedP1BasisVec hm ⟨m, Nat.lt_succ_self m⟩ := by
  have hfinrank : Module.finrank ℚ (ChenRuanCohomology (weightedP1SectorGrading m hm)) = m + 1 := by
    rw [(weightedP1CoordEquiv hm).finrank_eq, Module.finrank_fin_fun]
  have h1_lt : (1 : ℕ) < m := by omega
  have h1_lt' : (1 : ℕ) < m + 1 := Nat.lt_succ_of_lt h1_lt
  let u1 := weightedP1RescaledBasisVec hm ⟨1, h1_lt'⟩
  have hgen_eq : weightedP1BasisVec hm ⟨1, by omega⟩ = u1 := by
    change weightedP1BasisVec hm ⟨1, h1_lt'⟩ = weightedP1RescaledBasisVec hm ⟨1, h1_lt'⟩
    rw [weightedP1RescaledBasisVec_eq_basisVec]; simp [h1_lt]
  have hgen_deg : weightedP1BasisVec hm ⟨1, by omega⟩ ∈
      chenRuanGradedPiece (weightedP1SectorGrading m hm) (2 / (m : ℚ)) := by
    have hmem := singleSectorClass_mem_gradedPiece (weightedP1SectorGrading m hm) ⟨1, h1_lt⟩
      ⟨0, Nat.zero_lt_succ _⟩ (weightedP1Elem hm _ 0 1 (Or.inl (Or.inl rfl)))
    have hdeg : chenRuanDeg (weightedP1SectorGrading m hm) ⟨1, h1_lt⟩ 0 = 2 / (m : ℚ) := by
      rw [chenRuanDeg, weightedP1_age]; dsimp; ring
    rw [hdeg] at hmem
    simpa [weightedP1BasisVec, h1_lt] using hmem
  have hpow : ∀ k : ℕ, (hk : k ≤ m) →
      chenRuanPow (weightedP1FrobeniusAlgebra m hm) u1 k =
        weightedP1RescaledBasisVec hm ⟨k, Nat.lt_succ_of_le hk⟩ := by
    intro k; induction k with
    | zero => intro _; simp only [chenRuanPow]; rfl
    | succ k ih =>
      intro hk_le; simp only [chenRuanPow]
      change chenRuanProduct (weightedP1SectorGrading m hm) (weightedP1ThreePt m hm) u1
          (chenRuanPow (weightedP1FrobeniusAlgebra m hm) u1 k) = _
      rw [ih (by omega)]; exact weightedP1_mul_rescaled hm (by omega)
  refine ⟨hfinrank, hgen_deg, fun k _ hk_lt ↦ ?_, ?_⟩
  · rw [hgen_eq, hpow k hk_lt.le, weightedP1RescaledBasisVec_eq_basisVec]; simp [hk_lt]
  · rw [hgen_eq, hpow m le_rfl, weightedP1RescaledBasisVec_eq_basisVec]; simp

/-- **Hypothesis-Sharpness Witness (Coarse vs. Orbifold Cohomology of $\mathbb{P}(1, m)$)**:
for every $m \ge 2$, the untwisted coarse cohomology $\mathrm{H}^*(|\mathbb{P}(1, m)|; \mathbb{Q})
\cong \mathbb{Q}^2$ has dimension $2 < m + 1$, so omitting the $m - 1$ twisted sectors strictly
fails to recover $\mathrm{H}^\bullet_{\mathrm{CR}}(\mathbb{P}(1, m); \mathbb{Q})$. -/
theorem not_finrank_coarse_eq_chenRuan_weighted_p1 {m : ℕ} (hm : 2 ≤ m) :
    Module.finrank ℚ (Fin 2 → ℚ) ≠
      Module.finrank ℚ (ChenRuanCohomology (weightedP1SectorGrading m hm)) := by
  rw [Module.finrank_fin_fun, (chen_ruan_weighted_p1_witness hm).1]; omega

end WeightedP1Witness

end AlgebraicGeometry.Cohomology

end
