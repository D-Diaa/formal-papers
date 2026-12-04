module

public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.GenericSmoothness
public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.LinearProjection
public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.SecantVariety
public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.Veronese
public import PaperLib.AlgebraicGeometry.Singularity.OrdinarySurface

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.AlgebraicGeometry.ProjectiveSpace.Severi.SeveriVeronese
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Projective Surface Projections, Secant Classification, and Projected Hyperplanes

Reusable theory for linear projections of projective surfaces and hyperplanes over fields:
general linear projections avoiding proper loci (`projDim K Z < r`), distinct projected hyperplanes
through a center, surface `2`-secant dimension bounds and Severi's classification with Veronese,
joint-satisfiability, and sharpness witnesses, and Zariski-open General Projection and Franchetta
statements with the Steiner Roman surface sharpness witness.

## Main declarations

- **General projection avoidance**:
  `Projectivization.vanishingIdeal_affineCone_ne_bot_of_projDim_lt`,
  `Projectivization.exists_notMem_iUnion_of_projDim_lt`,
  `Projectivization.exists_surjective_linearProjection_ker_eq`,
  `Projectivization.exists_surjective_linearProjection_avoiding_of_projDim_lt`,
  `Projectivization.exists_surjective_linearProjection_of_projDim_lt`.
- **Projected hyperplanes**: `Projectivization.map_ne_of_ker_le`,
  `Projectivization.finrank_map_add_finrank_ker`,
  `Projectivization.linearProjection_image_hyperplane_ne_of_ne`,
  `Projectivization.witness_linearProjection_image_hyperplane_rat`.
- **Surface secant dimension & Severi classification**:
  `Projectivization.projDim_secantVariety_surface_le_five`,
  `Projectivization.veroneseSurfaceChartRat`, `Projectivization.IsSecantDefectiveSurfaceInP5`,
  `Projectivization.veroneseSurface_secant_defective_rat`,
  `Projectivization.not_isSecantDefectiveSurfaceInP5_univ_rat`,
  `Projectivization.projZariskiClosure_range_veronese`,
  `Projectivization.isNondegenerate_range_veronese_three_two`,
  `Projectivization.isNondegenerate_image_map_linearEquiv`,
  `Projectivization.veronese_satisfies_severi_hypotheses`,
  `Projectivization.not_veronese_plane_in_P5`,
  `Projectivization.not_veronese_quarticCone_in_P5`,
  `Projectivization.severi_secant_classification`,
  `Projectivization.projDim_secantVariety_eq_five_of_not_veronese`.
- **General projection, Franchetta & Steiner Roman witness**:
  `Projectivization.GeneralProjectionHasOrdinarySingularities`,
  `Projectivization.exists_general_projection_ordinary_of_projDim_lt`,
  `Projectivization.FranchettaDoubleCurveIrreducible`, `Projectivization.steinerRomanPoly`,
  `Projectivization.steinerRoman_doubleCurve_reducible_rat`.
-/

public section

open MvPolynomial
open scoped LinearAlgebra.Projectivization

namespace Projectivization

/-! ### Part 1: General linear projections avoiding proper projective loci -/

section GeneralProjectionExistence

/-- Any projective subset $Z \subseteq \mathbb{P}^r_K$ with `projDim K Z < r` has a nonzero
affine-cone vanishing ideal. -/
theorem vanishingIdeal_affineCone_ne_bot_of_projDim_lt {K : Type*} [Field K] {r : ℕ}
    {Z : Set (ℙ K (Fin (r + 1) → K))} (hlt : projDim K Z < r) :
    vanishingIdeal K (affineCone Z) ≠ ⊥ := by
  intro hIbot
  have hkrull := ringKrullDim_quotient_vanishingIdeal_affineCone (K := K) Z
  rw [hIbot, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
    TauCeti.ringKrullDim_eq_toNat_trdeg K (MvPolynomial (Fin (r + 1)) K),
    trdeg_of_isDomain] at hkrull
  have hcone_eq : affineConeDim K Z = r + 1 := by
    exact_mod_cast (by simpa using hkrull.symm :
      (affineConeDim K Z : WithBot ℕ∞) = ((r + 1 : ℕ) : WithBot ℕ∞))
  rw [projDim_def, hcone_eq] at hlt; omega

/-- Over an infinite field $K$, any nonempty finite family $(Z_i)_{i \in \iota}$ of proper
projective subsets of $\mathbb{P}^r_K$ ($\dim Z_i < r$) misses some point $p \in \mathbb{P}^r_K$. -/
theorem exists_notMem_iUnion_of_projDim_lt {K ι : Type*} [Field K] [Infinite K]
    [Finite ι] [Nonempty ι] {r : ℕ}
    {Z : ι → Set (ℙ K (Fin (r + 1) → K))} (hlt : ∀ i, projDim K (Z i) < r) :
    ∃ p : ℙ K (Fin (r + 1) → K), ∀ i, p ∉ Z i := by
  have := Fintype.ofFinite ι
  choose f hf hf0 using fun i ↦
    Submodule.exists_mem_ne_zero_of_ne_bot (vanishingIdeal_affineCone_ne_bot_of_projDim_lt (hlt i))
  have hprod_ne : (∏ i : ι, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hf0 i
  obtain ⟨v, hv⟩ : ∃ v : Fin (r + 1) → K, eval v (∏ i : ι, f i) ≠ 0 := by
    by_contra hall; push Not at hall; exact hprod_ne (funext fun v ↦ by simpa using hall v)
  rw [map_prod] at hv
  have hfi : ∀ i, eval v (f i) ≠ 0 := fun i h0 ↦ hv (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have hv0 : v ≠ 0 := by
    rintro rfl; obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact hfi i₀ (by simpa [aeval_eq_eval] using
      mem_vanishingIdeal_iff.mp (hf i₀) 0 (mem_affineCone_iff.mpr (Or.inl rfl)))
  exact ⟨mk K v hv0, fun i hm ↦ hfi i <| by
    simpa [aeval_eq_eval] using
      mem_vanishingIdeal_iff.mp (hf i) v (mem_affineCone_iff.mpr (Or.inr ⟨hv0, hm⟩))⟩

/-- Over an infinite field, two proper loci in $\mathbb{P}^r_K$ miss a point $p \notin Z \cup S$. -/
theorem exists_notMem_union_of_projDim_lt {K : Type*} [Field K] [Infinite K] {r : ℕ}
    {Z S : Set (ℙ K (Fin (r + 1) → K))} (hZ : projDim K Z < r) (hS : projDim K S < r) :
    ∃ p : ℙ K (Fin (r + 1) → K), p ∉ Z ∧ p ∉ S :=
  let ⟨p, hp⟩ := exists_notMem_iUnion_of_projDim_lt (Z := ![Z, S])
    (fun i ↦ by fin_cases i <;> assumption)
  ⟨p, hp 0, hp 1⟩

/-- Over an infinite field, a locus $Z \subseteq \mathbb{P}^r_K$ ($\dim Z < r$) misses a point. -/
theorem exists_notMem_of_projDim_lt {K : Type*} [Field K] [Infinite K] {r : ℕ}
    {Z : Set (ℙ K (Fin (r + 1) → K))} (hlt : projDim K Z < r) :
    ∃ p : ℙ K (Fin (r + 1) → K), p ∉ Z :=
  let ⟨p, hp, _⟩ := exists_notMem_union_of_projDim_lt hlt hlt; ⟨p, hp⟩

/-- The projectivization of the $1$-dimensional line `p.submodule` is `{p}`. -/
theorem coe_projectivization_submodule_eq_singleton {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] (p : ℙ K V) :
    (p.submodule.projectivization : Set (ℙ K V)) = {p} := by
  rw [← Subspace.submodule_span_singleton p, Submodule.projectivization,
    OrderIso.symm_apply_apply, coe_span_singleton]

/-- Every $p \in \mathbb{P}_K(K^{r+1})$ is the kernel of a surjection $K^{r+1} \to K^r$. -/
theorem exists_surjective_linearProjection_ker_eq {K : Type*} [Field K] {r : ℕ}
    (p : ℙ K (Fin (r + 1) → K)) :
    ∃ G : (Fin (r + 1) → K) →ₗ[K] (Fin r → K),
      Function.Surjective G ∧ LinearMap.ker G = p.submodule := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (r + 1), p.rep i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact p.rep_ne_zero (funext hall)
  let G : (Fin (r + 1) → K) →ₗ[K] (Fin r → K) :=
    { toFun := fun v j ↦ v (i₀.succAbove j) - (v i₀ / p.rep i₀) * p.rep (i₀.succAbove j)
      map_add' := fun _ _ ↦ by ext j; simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ ↦ by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  refine ⟨G, fun w ↦ ⟨i₀.insertNth 0 w, by ext j; simp [G]⟩, le_antisymm ?_ ?_⟩
  · intro v hv; rw [LinearMap.mem_ker] at hv; rw [p.submodule_eq, Submodule.mem_span_singleton]
    refine ⟨v i₀ / p.rep i₀, funext <| Fin.succAboveCases i₀
      (by simp [div_mul_cancel₀ _ hi₀]) fun j ↦ ?_⟩
    have hj := congrFun hv j
    simp only [G, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, sub_eq_zero] at hj
    simpa [Pi.smul_apply, smul_eq_mul] using hj.symm
  · rw [p.submodule_eq, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    ext j; simp [G, div_self hi₀]

/-- Over an infinite field $K$, given a finite family $(Z_i)_{i \in \iota}$ and a subset $S$ in
$\mathbb{P}^r_K$ with $\dim Z_i < r$ and $\dim S < r$, there exists a surjective linear projection
$G : K^{r+1} \to K^r$ whose projective center misses every $Z_i$ and whose domain contains $S$. -/
theorem exists_surjective_linearProjection_avoiding_of_projDim_lt {K ι : Type*}
    [Field K] [Infinite K] [Finite ι] {r : ℕ}
    {Z : ι → Set (ℙ K (Fin (r + 1) → K))} {S : Set (ℙ K (Fin (r + 1) → K))}
    (hZ : ∀ i, projDim K (Z i) < r) (hS : projDim K S < r) :
    ∃ G : (Fin (r + 1) → K) →ₗ[K] (Fin r → K), Function.Surjective G ∧
      (∀ i, Disjoint (Z i) ((LinearMap.ker G).projectivization : Set (ℙ K (Fin (r + 1) → K)))) ∧
      S ⊆ linearProjectionDomain G := by
  let fam : Option ι → Set (ℙ K (Fin (r + 1) → K)) | none => S | some i => Z i
  obtain ⟨p, hp⟩ := exists_notMem_iUnion_of_projDim_lt (Z := fam)
    (fun o ↦ match o with | none => hS | some i => hZ i)
  obtain ⟨G, hsurj, hker⟩ := exists_surjective_linearProjection_ker_eq p
  have hcenter : ((LinearMap.ker G).projectivization : Set (ℙ K (Fin (r + 1) → K))) = {p} := by
    rw [hker, coe_projectivization_submodule_eq_singleton]
  refine ⟨G, hsurj, fun i ↦ by rw [hcenter]; exact Set.disjoint_singleton_right.mpr (hp (some i)),
    fun q hqS ↦ ?_⟩
  rw [mem_linearProjectionDomain_iff_disjoint, Submodule.disjoint_def]
  intro v hv hvker; by_contra hv0
  have hmk : mk K v hv0 = q := by
    rw [← q.mk_rep, mk_eq_mk_iff']; rwa [q.submodule_eq, Submodule.mem_span_singleton] at hv
  have hmem : mk K v hv0 ∈ ((LinearMap.ker G).projectivization : Set (ℙ K (Fin (r + 1) → K))) :=
    (Submodule.mk_mem_projectivization_iff (LinearMap.ker G) hv0).mpr hvker
  rw [hmk, hcenter, Set.mem_singleton_iff] at hmem; exact hp none (hmem ▸ hqS)

/-- Over an infinite field $K$, given proper loci $Z, S \subseteq \mathbb{P}^r_K$ ($\dim Z < r$,
$\dim S < r$), there exists a surjective linear projection $G : K^{r+1} \to K^r$ with center
disjoint from $Z$ and domain containing $S$. -/
theorem exists_surjective_linearProjection_of_projDim_lt {K : Type*} [Field K] [Infinite K]
    {r : ℕ} {Z S : Set (ℙ K (Fin (r + 1) → K))}
    (hZ : projDim K Z < r) (hS : projDim K S < r) :
    ∃ G : (Fin (r + 1) → K) →ₗ[K] (Fin r → K), Function.Surjective G ∧
      Disjoint Z ((LinearMap.ker G).projectivization : Set (ℙ K (Fin (r + 1) → K))) ∧
      S ⊆ linearProjectionDomain G :=
  let ⟨G, hsurj, hdisj, hdom⟩ := exists_surjective_linearProjection_avoiding_of_projDim_lt
    (Z := fun _ : Unit ↦ Z) (fun _ ↦ hZ) hS
  ⟨G, hsurj, hdisj (), hdom⟩

end GeneralProjectionExistence

/-! ### Part 2: Projected hyperplanes containing a projection center -/

section ProjectedHyperplanes

/-- Distinct submodules containing `LinearMap.ker G` have distinct images under `G`. -/
theorem map_ne_of_ker_le {K V W : Type*} [Ring K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (G : V →ₗ[K] W) {H₁ H₂ : Submodule K V}
    (hker₁ : LinearMap.ker G ≤ H₁) (hker₂ : LinearMap.ker G ≤ H₂) (hne : H₁ ≠ H₂) :
    H₁.map G ≠ H₂.map G := fun heq ↦ hne <| by
  have h1 : (H₁.map G).comap G = H₁ := by rw [Submodule.comap_map_eq, sup_eq_left.mpr hker₁]
  have h2 : (H₂.map G).comap G = H₂ := by rw [Submodule.comap_map_eq, sup_eq_left.mpr hker₂]
  rw [← h1, heq, h2]

/-- Rank-nullity for a finite-dimensional submodule containing `LinearMap.ker G`:
$\dim(G(H)) + \dim(\ker G) = \dim H$. -/
theorem finrank_map_add_finrank_ker {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (G : V →ₗ[K] W) (H : Submodule K V) [Module.Finite K H] (hker : LinearMap.ker G ≤ H) :
    Module.finrank K (H.map G) + Module.finrank K (LinearMap.ker G) = Module.finrank K H := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (G.domRestrict H)
  have hker_eq : LinearMap.ker (G.domRestrict H) ≃ₗ[K] LinearMap.ker G :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun y ↦ ⟨⟨y.1, hker y.2⟩, y.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rwa [LinearMap.range_domRestrict, hker_eq.finrank_eq] at hrn

/-- **Projected distinct planes through a center in $\mathbb{P}^3$**: a surjective linear
projection $G : K^4 \to K^3$ maps any two distinct $3$-dimensional subspaces $H_1, H_2 \le K^4$
containing $\ker G$ to distinct $2$-dimensional subspaces of $K^3$ (distinct lines in
$\mathbb{P}^2$). -/
theorem linearProjection_image_hyperplane_ne_of_ne {K : Type*} [Field K]
    (G : (Fin 4 → K) →ₗ[K] (Fin 3 → K)) (hG : Function.Surjective G)
    {H₁ H₂ : Submodule K (Fin 4 → K)}
    (hker₁ : LinearMap.ker G ≤ H₁) (hker₂ : LinearMap.ker G ≤ H₂)
    (hne : H₁ ≠ H₂) (hdim₁ : Module.finrank K H₁ = 3) (hdim₂ : Module.finrank K H₂ = 3) :
    H₁.map G ≠ H₂.map G ∧ Module.finrank K (H₁.map G) = 2 ∧ Module.finrank K (H₂.map G) = 2 ∧
      (H₁.map G).projectivization ≠ (H₂.map G).projectivization := by
  have hker_dim : Module.finrank K (LinearMap.ker G) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker G
    rw [LinearMap.range_eq_top.mpr hG, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrn; omega
  have hmap_ne := map_ne_of_ker_le G hker₁ hker₂ hne
  have h1 := finrank_map_add_finrank_ker G H₁ hker₁
  have h2 := finrank_map_add_finrank_ker G H₂ hker₂
  exact ⟨hmap_ne, by omega, by omega,
    fun hproj ↦ hmap_ne (Submodule.projectivization.injective hproj)⟩

private lemma finrank_ker_surj_fin4 (f : (Fin 4 → ℚ) →ₗ[ℚ] ℚ) (hf : Function.Surjective f) :
    Module.finrank ℚ (LinearMap.ker f) = 3 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, Module.finrank_self,
    Module.finrank_fin_fun] at hrn; omega

/-- Positive and sharpness witnesses over $\mathbb{Q}$ for projected planes in $\mathbb{P}^3$:
$(x_0, x_1, x_2, x_3) \mapsto (x_0, x_1, x_2)$ maps $x_0 = 0$ and $x_1 = 0$ (containing $\ker G$)
to distinct lines in $\mathbb{P}^2$, whereas $x_3 = 0$ and $x_3 = x_0$ both surject onto
$\mathbb{Q}^3$. -/
theorem witness_linearProjection_image_hyperplane_rat :
    (∃ (G : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (H₁ H₂ : Submodule ℚ (Fin 4 → ℚ)),
      Function.Surjective G ∧ LinearMap.ker G ≤ H₁ ∧ LinearMap.ker G ≤ H₂ ∧ H₁ ≠ H₂ ∧
      Module.finrank ℚ H₁ = 3 ∧ Module.finrank ℚ H₂ = 3 ∧
      (H₁.map G).projectivization ≠ (H₂.map G).projectivization) ∧
    (∃ (G : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (H₁ H₂ : Submodule ℚ (Fin 4 → ℚ)),
      Function.Surjective G ∧ H₁ ≠ H₂ ∧
      Module.finrank ℚ H₁ = 3 ∧ Module.finrank ℚ H₂ = 3 ∧ H₁.map G = H₂.map G) := by
  let G : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun v j ↦ v j.castSucc, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hsurj : Function.Surjective G := fun w ↦ ⟨![w 0, w 1, w 2, 0], by ext j; fin_cases j <;> rfl⟩
  let p (i : Fin 4) : (Fin 4 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj i
  have hdimH₀ := finrank_ker_surj_fin4 (p 0) fun c ↦ ⟨![c, 0, 0, 0], rfl⟩
  have hdimH₁ := finrank_ker_surj_fin4 (p 1) fun c ↦ ⟨![0, c, 0, 0], rfl⟩
  have hdimK₀ := finrank_ker_surj_fin4 (p 3) fun c ↦ ⟨![0, 0, 0, c], rfl⟩
  have hdimK₁ := finrank_ker_surj_fin4 (p 3 - p 0) fun c ↦ ⟨![0, 0, 0, c], by simp [p]⟩
  have hker₀ : LinearMap.ker G ≤ LinearMap.ker (p 0) := fun _ hv ↦ congrFun hv 0
  have hker₁ : LinearMap.ker G ≤ LinearMap.ker (p 1) := fun _ hv ↦ congrFun hv 1
  have hneH : LinearMap.ker (p 0) ≠ LinearMap.ker (p 1) := fun h ↦ by
    have hm : (![0, 1, 0, 0] : Fin 4 → ℚ) ∈ LinearMap.ker (p 1) := h ▸ rfl; simp [p] at hm
  have hneK : LinearMap.ker (p 3) ≠ LinearMap.ker (p 3 - p 0) := fun h ↦ by
    have hm : (![1, 0, 0, 0] : Fin 4 → ℚ) ∈ LinearMap.ker (p 3 - p 0) := h ▸ rfl; simp [p] at hm
  have hmapK : (LinearMap.ker (p 3)).map G = (LinearMap.ker (p 3 - p 0)).map G :=
    (eq_top_iff.mpr fun w _ ↦ ⟨![w 0, w 1, w 2, 0], rfl, by ext j; fin_cases j <;> rfl⟩).trans
      (eq_top_iff.mpr fun w _ ↦
        ⟨![w 0, w 1, w 2, w 0], by simp [p], by ext j; fin_cases j <;> rfl⟩).symm
  exact ⟨⟨G, LinearMap.ker (p 0), LinearMap.ker (p 1), hsurj, hker₀, hker₁, hneH, hdimH₀, hdimH₁,
    (linearProjection_image_hyperplane_ne_of_ne G hsurj hker₀ hker₁ hneH hdimH₀ hdimH₁).2.2.2⟩,
    ⟨G, LinearMap.ker (p 3), LinearMap.ker (p 3 - p 0), hsurj, hneK, hdimK₀, hdimK₁, hmapK⟩⟩

end ProjectedHyperplanes

/-! ### Part 3: Secant dimension of surfaces, Severi classification, and Veronese defectivity -/

section SurfaceSecantAndSeveri

/-- The $2$-secant variety $\mathrm{Sec}(S)$ of a nonempty irreducible surface
$S \subseteq \mathbb{P}_K(K^{r+1})$ over an infinite field has projective dimension at most $5$. -/
theorem projDim_secantVariety_surface_le_five {K : Type*} [Field K] [Infinite K] {r : ℕ}
    {S : Set (ℙ K (Fin (r + 1) → K))}
    (hirr : (vanishingIdeal K (affineCone S)).IsPrime)
    (hS : S.Nonempty) (hdim : projDim K S = 2) :
    projDim K (secantVariety 2 S) ≤ 5 := by
  have hle := projDim_secantVariety_le_expectedSecantDim_of_isPrime hirr hS 2
  rw [hdim, expectedSecantDim_def] at hle; exact hle.trans (min_le_left _ _)

/-- Affine chart of the quadratic Veronese surface $V_2 \subset \mathbb{P}^5_{\mathbb{Q}}$. -/
noncomputable def veroneseSurfaceChartRat : Set (ℙ ℚ (Fin 6 → ℚ)) :=
  let ψ : Fin 6 → MvPolynomial (Fin 2) ℚ :=
    ![1, X 0, X 1, X 0 ^ 2, X 0 * X 1, X 1 ^ 2]
  Set.range fun u : Fin 2 → ℚ ↦
    mk ℚ (fun i ↦ eval u (ψ i)) (by intro h; simpa [ψ] using congrFun h 0)

theorem veroneseSurfaceChartRat_def : veroneseSurfaceChartRat =
    let ψ : Fin 6 → MvPolynomial (Fin 2) ℚ := ![1, X 0, X 1, X 0 ^ 2, X 0 * X 1, X 1 ^ 2]
    Set.range fun u : Fin 2 → ℚ ↦
      mk ℚ (fun i ↦ eval u (ψ i)) (by intro h; simpa [ψ] using congrFun h 0) := by rfl

/-- A surface $S \subset \mathbb{P}^5_K$ is secant defective in $\mathbb{P}^5$ if it is
$2$-secant defective and satisfies $\dim \mathrm{Sec}(S) < 5$. -/
def IsSecantDefectiveSurfaceInP5 (K : Type*) [Field K] (S : Set (ℙ K (Fin 6 → K))) : Prop :=
  IsSecantDefective K 2 S ∧ projDim K (secantVariety 2 S) < 5

theorem isSecantDefectiveSurfaceInP5_def (K : Type*) [Field K] (S : Set (ℙ K (Fin 6 → K))) :
    IsSecantDefectiveSurfaceInP5 K S ↔
      IsSecantDefective K 2 S ∧ projDim K (secantVariety 2 S) < 5 := by rfl

/-- Positive witness for `IsSecantDefectiveSurfaceInP5`: $V_2 \subset \mathbb{P}^5_{\mathbb{Q}}$
is $2$-secant defective with $\dim \mathrm{Sec}(V_2) < 5$. -/
theorem veroneseSurface_secant_defective_rat :
    IsSecantDefectiveSurfaceInP5 ℚ veroneseSurfaceChartRat := by
  have hdef : IsSecantDefective ℚ 2 veroneseSurfaceChartRat := isSecantDefective_veroneseSurface_rat
  have hlt := (isSecantDefective_def (K := ℚ) 2 veroneseSurfaceChartRat).mp hdef
  rw [expectedSecantDim_def] at hlt; simp only [Fintype.card_fin] at hlt
  exact ⟨hdef, lt_of_lt_of_le hlt (min_le_right _ _)⟩

/-- Negative witness for `IsSecantDefectiveSurfaceInP5`: $\mathbb{P}^5_{\mathbb{Q}}$ has
$\dim \mathrm{Sec}(\mathbb{P}^5_{\mathbb{Q}}) = 5$ and fails `IsSecantDefectiveSurfaceInP5`. -/
theorem not_isSecantDefectiveSurfaceInP5_univ_rat :
    ¬ IsSecantDefectiveSurfaceInP5 ℚ (Set.univ : Set (ℙ ℚ (Fin 6 → ℚ))) := by
  intro h
  have hsec : secantVariety 2 (Set.univ : Set (ℙ ℚ (Fin 6 → ℚ))) = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ by
      rw [secantVariety_def, secantLocus_two]
      exact subset_projZariskiClosure _ (subset_secantSet _ trivial)
  have hlt := h.2; rw [hsec] at hlt
  obtain ⟨_, hp⟩ := exists_notMem_of_projDim_lt (K := ℚ) (r := 5) hlt; exact hp trivial

private theorem veroneseDim_three_two_eq_six : TauCeti.veroneseDim 3 2 = 6 := by
  have hcard : (Finset.Nat.antidiagonalTuple 3 2).card = 6 := by decide
  have heq := Fintype.card_congr ((TauCeti.veroneseExponentEquiv 3 2).trans
    { toFun := fun α ↦ (⟨α.1, Finset.Nat.mem_antidiagonalTuple.mpr α.2⟩ :
        ↥(Finset.Nat.antidiagonalTuple 3 2))
      invFun := fun α ↦ ⟨α.1, Finset.Nat.mem_antidiagonalTuple.mp α.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl })
  rwa [Fintype.card_fin, Fintype.card_coe, hcard] at heq

/-- Over any field `K` and degree `d ≠ 0`, `Set.range (veronese (N := N) K d)` is Zariski-closed
in `ℙ K (Fin (TauCeti.veroneseDim N d) → K)`. -/
theorem projZariskiClosure_range_veronese {K : Type*} [Field K] {N d : ℕ} (hd : d ≠ 0) :
    projZariskiClosure (Set.range (veronese (N := N) K d)) =
      Set.range (veronese (N := N) K d) := by
  refine subset_antisymm ?_ (subset_projZariskiClosure _)
  intro x hx
  rw [← x.mk_rep, mk_mem_projZariskiClosure_iff, mem_zariskiClosure_iff] at hx
  rw [range_veronese_eq_zeroLocus hd, ← x.mk_rep,
    mk_mem_zeroLocus_iff (TauCeti.isHomogeneous_veroneseRelation K N d)]
  intro q
  have hmem : TauCeti.veroneseRelation K N d q ∈
      vanishingIdeal K (affineCone (Set.range (veronese (N := N) K d))) := by
    rw [range_veronese_eq_zeroLocus hd, mem_vanishingIdeal_iff]
    intro v hv; rw [mem_affineCone_iff] at hv
    rcases hv with rfl | ⟨hv, hzv⟩
    · rw [aeval_eq_eval, TauCeti.eval_veroneseRelation]; simp
    · simpa [aeval_eq_eval] using
        (mk_mem_zeroLocus_iff (TauCeti.isHomogeneous_veroneseRelation K N d) v hv).mp hzv q
  simpa [aeval_eq_eval] using hx _ hmem

private lemma fin3_sum_two_cases (α : Fin 3 → ℕ) (hα : ∑ i, α i = 2) :
    (∃ i : Fin 3, α = Pi.single i 2) ∨
      (∃ i j : Fin 3, i ≠ j ∧ α = Pi.single i 1 + Pi.single j 1) := by
  rw [Fin.sum_univ_three] at hα
  rcases (by omega : α 0 = 0 ∨ α 0 = 1 ∨ α 0 = 2) with ha | ha | ha <;>
    rcases (by omega : α 1 = 0 ∨ α 1 = 1 ∨ α 1 = 2) with hb | hb | hb <;>
    rcases (by omega : α 2 = 0 ∨ α 2 = 1 ∨ α 2 = 2) with hc | hc | hc <;> try (exfalso; omega)
  · exact Or.inl ⟨2, by ext m; fin_cases m <;> simp [ha, hb, hc]⟩
  · exact Or.inr ⟨1, 2, by decide, by ext m; fin_cases m <;> simp [ha, hb, hc]⟩
  · exact Or.inl ⟨1, by ext m; fin_cases m <;> simp [ha, hb, hc]⟩
  · exact Or.inr ⟨0, 2, by decide, by ext m; fin_cases m <;> simp [ha, hb, hc]⟩
  · exact Or.inr ⟨0, 1, by decide, by ext m; fin_cases m <;> simp [ha, hb, hc]⟩
  · exact Or.inl ⟨0, by ext m; fin_cases m <;> simp [ha, hb, hc]⟩

/-- Over any field `K`, the quadratic Veronese surface $\nu_2(\mathbb{P}^2_K)$ is nondegenerate in
$\mathbb{P}_K(K^{\mathrm{veroneseDim}(3, 2)})$. -/
theorem isNondegenerate_range_veronese_three_two {K : Type*} [Field K] :
    IsNondegenerate (Set.range (veronese (N := 3) K 2)) := by
  rw [isNondegenerate_def, Subspace.span_eq_projectivization_iSup]
  have htop : (⨆ p ∈ Set.range (veronese (N := 3) K 2), p.submodule) = ⊤ := by
    rw [eq_top_iff]; intro w _
    rw [show w = ∑ k : Fin (TauCeti.veroneseDim 3 2), w k • Pi.single k (1 : K) by
      ext k; simp [Finset.sum_apply, Pi.single_apply]]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    have hmem_v : ∀ (v : Fin 3 → K) (hv : v ≠ 0),
        TauCeti.veroneseMonomials 2 v ∈
          ⨆ p ∈ Set.range (veronese (N := 3) K 2), p.submodule := fun v hv ↦
      le_iSup₂ (f := fun p (_ : p ∈ Set.range (veronese (N := 3) K 2)) ↦ p.submodule)
        (veronese (N := 3) K 2 (mk K v hv)) ⟨mk K v hv, rfl⟩ <| by
          rw [veronese_mk, submodule_mk]; exact Submodule.subset_span rfl
    have hm_single : ∀ (i : Fin 3) (k' : Fin (TauCeti.veroneseDim 3 2)),
        TauCeti.veroneseMonomials 2 (Pi.single i (1 : K)) k' =
          if TauCeti.veroneseExponent 3 2 k' = Pi.single i 2 then 1 else 0 := fun i k' ↦ by
      rw [TauCeti.veroneseMonomials_apply]
      split_ifs with h
      · rw [h]; exact Finset.prod_eq_one fun m _ ↦ by by_cases hm : m = i <;> simp [hm]
      · have hex : ∃ m ≠ i, TauCeti.veroneseExponent 3 2 k' m ≠ 0 := by
          by_contra! h0; apply h; ext m
          by_cases hm : m = i
          · subst hm; have hs := TauCeti.sum_veroneseExponent (N := 3) 2 k'
            rw [Fin.sum_univ_three] at hs; fin_cases m <;> simp_all
          · simp [hm, h0 m hm]
        obtain ⟨m, hmi, hm0⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hmi, zero_pow hm0])
    rcases fin3_sum_two_cases (TauCeti.veroneseExponent 3 2 k)
        (TauCeti.sum_veroneseExponent (N := 3) 2 k) with ⟨i, hi⟩ | ⟨i, j, hij, hij_eq⟩
    · have hsingle : TauCeti.veroneseMonomials 2 (Pi.single i (1 : K)) = Pi.single k (1 : K) := by
        ext k'; rw [hm_single, Pi.single_apply]
        by_cases hk' : k' = k
        · subst hk'; simp [hi]
        · have hne : TauCeti.veroneseExponent 3 2 k' ≠ Pi.single i 2 :=
            fun h ↦ hk' (TauCeti.veroneseExponent_injective 2 (h.trans hi.symm))
          simp [hk', hne]
      rw [← hsingle]; exact hmem_v _ (by intro h; simpa using congrFun h i)
    · let vij : Fin 3 → K := Pi.single i 1 + Pi.single j 1
      have hpair : TauCeti.veroneseMonomials 2 vij -
          TauCeti.veroneseMonomials 2 (Pi.single i (1 : K)) -
          TauCeti.veroneseMonomials 2 (Pi.single j (1 : K)) = Pi.single k (1 : K) := by
        ext k'
        simp only [Pi.sub_apply, hm_single, Pi.single_apply]
        set β := TauCeti.veroneseExponent 3 2 k'
        by_cases hm : ∃ m : Fin 3, m ≠ i ∧ m ≠ j ∧ β m ≠ 0
        · obtain ⟨m, hmi, hmj, hm0⟩ := hm
          have hz : TauCeti.veroneseMonomials 2 vij k' = 0 := by
            rw [TauCeti.veroneseMonomials_apply]
            have hm0' : TauCeti.veroneseExponent 3 2 k' m ≠ 0 := hm0
            exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp [vij, hmi, hmj, hm0'])
          have hni : β ≠ Pi.single i 2 := fun h ↦ hm0 (by simpa [hmi] using congrFun h m)
          have hnj : β ≠ Pi.single j 2 := fun h ↦ hm0 (by simpa [hmj] using congrFun h m)
          have hnk : k' ≠ k := fun h ↦ hm0 <| by
            have := congrFun ((congrArg (TauCeti.veroneseExponent 3 2) h).trans hij_eq) m
            simpa [β, hmi, hmj] using this
          rw [hz]; simp [hni, hnj, hnk]
        · push Not at hm
          have hp : TauCeti.veroneseMonomials 2 vij k' = 1 := by
            rw [TauCeti.veroneseMonomials_apply]
            refine Finset.prod_eq_one fun m _ ↦ ?_
            by_cases hmi : m = i
            · subst hmi; simp [vij, hij]
            · by_cases hmj : m = j
              · subst hmj; simp [vij, hij.symm]
              · simp [vij, hmi, hmj, show TauCeti.veroneseExponent 3 2 k' m = 0 from hm m hmi hmj]
          have hsum_ij : β i + β j = 2 := by
            have hs : ∑ m : Fin 3, β m = 2 := TauCeti.sum_veroneseExponent (N := 3) 2 k'
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _
              (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)] at hs
            have hrest : ∑ m ∈ (Finset.univ.erase i).erase j, β m = 0 :=
              Finset.sum_eq_zero fun m hm' ↦ by
                have hm1 := Finset.mem_erase.mp hm'
                exact hm m (Finset.mem_erase.mp hm1.2).1 hm1.1
            omega
          have hone : ∀ a b : Fin 3, a ≠ b → (∀ m, m ≠ a → m ≠ b → β m = 0) →
              β a = 2 → β b = 0 → β = Pi.single a 2 ∧ β ≠ Pi.single b 2 ∧ k' ≠ k :=
            fun a b hab hmz ha2 hb0 ↦
              ⟨by ext m; if hma : m = a then simp [hma, ha2]
                  else if hmb : m = b then simp [hmb, hab.symm, hb0]
                  else simp [hma, hmz m hma hmb],
                fun h ↦ by have := congrFun h a; simp [ha2, hab] at this,
                fun h ↦ by
                  have h' := congrFun ((congrArg (TauCeti.veroneseExponent 3 2) h).trans hij_eq) a
                  have hle : (Pi.single i 1 + Pi.single j 1 : Fin 3 → ℕ) a ≤ 1 := by
                    simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> omega
                  change β a = _ at h'; omega⟩
          rcases (by omega : β i = 2 ∨ β j = 2 ∨ (β i = 1 ∧ β j = 1)) with hi2 | hj2 | ⟨hi1, hj1⟩
          · obtain ⟨hbi, hnj, hnk⟩ := hone i j hij hm hi2 (by omega)
            rw [hp, ite_eq_left hbi, ite_eq_right hnj, ite_eq_right hnk]; norm_num
          · obtain ⟨hbj, hni, hnk⟩ := hone j i hij.symm (fun m h1 h2 ↦ hm m h2 h1) hj2 (by omega)
            rw [hp, ite_eq_right hni, ite_eq_left hbj, ite_eq_right hnk]; norm_num
          · have hbk : k' = k := TauCeti.veroneseExponent_injective 2 <| hij_eq.symm ▸ by
              ext m
              simp only [Pi.add_apply, Pi.single_apply]
              split_ifs with hmi hmj hmj
              · exact absurd (hmi.symm.trans hmj) hij
              · simpa [hmi] using hi1
              · simpa [hmj] using hj1
              · simpa using hm m hmi hmj
            have hni : β ≠ Pi.single i 2 := fun h ↦ by have := congrFun h i; simp [hi1] at this
            have hnj : β ≠ Pi.single j 2 := fun h ↦ by have := congrFun h j; simp [hj1] at this
            rw [hp, ite_eq_right hni, ite_eq_right hnj, ite_eq_left hbk]; norm_num
      rw [← hpair]
      exact Submodule.sub_mem _ (Submodule.sub_mem _
        (hmem_v vij fun h ↦ by have := congrFun h i; simp [vij, hij] at this)
        (hmem_v _ (by intro h; simpa using congrFun h i)))
        (hmem_v _ (by intro h; simpa using congrFun h j))
  rw [htop]; exact Submodule.projectivization.map_top

/-- A linear equivalence preserves `Projectivization.IsNondegenerate`. -/
theorem isNondegenerate_image_map_linearEquiv {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (X : Set (ℙ K V)) :
    IsNondegenerate (Projectivization.map e.toLinearMap e.injective '' X) ↔ IsNondegenerate X := by
  rw [isNondegenerate_def, isNondegenerate_def, Subspace.span_eq_projectivization_iSup,
    Subspace.span_eq_projectivization_iSup]
  have hiSup : (⨆ q ∈ Projectivization.map e.toLinearMap e.injective '' X, q.submodule) =
      (⨆ p ∈ X, p.submodule).map e.toLinearMap := by
    rw [iSup_image]
    simp_rw [Submodule.map_iSup]
    refine iSup_congr fun p ↦ iSup_congr fun _ ↦ ?_
    induction p using Projectivization.ind with | h v hv =>
    rw [map_mk, submodule_mk, submodule_mk, Submodule.map_span, Set.image_singleton]
  rw [hiSup, ← Submodule.projectivization.map_top, EquivLike.apply_eq_iff_eq,
    ← Submodule.projectivization.map_top, EquivLike.apply_eq_iff_eq]
  exact ⟨fun h ↦ eq_top_iff.mpr fun v _ ↦ by
      have hm : e v ∈ (⨆ p ∈ X, p.submodule).map e.toLinearMap := h.symm ▸ Submodule.mem_top
      obtain ⟨u, hu, heu⟩ := Submodule.mem_map.mp hm
      exact e.injective heu ▸ hu,
    fun h ↦ h ▸ eq_top_iff.mpr fun w _ ↦
      Submodule.mem_map.mpr ⟨e.symm w, Submodule.mem_top, e.apply_symm_apply w⟩⟩

private lemma linMap_apply_eq_sum {K α β : Type*} [Field K] [Fintype α] [DecidableEq α]
    (e : (α → K) →ₗ[K] (β → K)) (x : α → K) (i : β) :
    e x i = ∑ j : α, e (Pi.single j 1) i * x j := by
  conv_lhs => rw [show x = ∑ j : α, x j • Pi.single j (1 : K) by ext j; simp [Pi.single_apply]]
  simp [Finset.sum_apply, mul_comm]

private noncomputable def evalEquivAlgHom {K ι₁ ι₂ : Type*} [Field K] [Fintype ι₁]
    [DecidableEq ι₁] (e : (ι₁ → K) →ₗ[K] (ι₂ → K)) :
    MvPolynomial ι₂ K →ₐ[K] MvPolynomial ι₁ K :=
  aeval fun i₂ : ι₂ ↦ ∑ i₁ : ι₁, C (e (Pi.single i₁ 1) i₂) * MvPolynomial.X i₁

private lemma eval_evalEquivAlgHom {K ι₁ ι₂ : Type*} [Field K] [Fintype ι₁] [DecidableEq ι₁]
    (e : (ι₁ → K) →ₗ[K] (ι₂ → K)) (f : MvPolynomial ι₂ K) (x : ι₁ → K) :
    eval x (evalEquivAlgHom e f) = eval (e x) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i₂ hp =>
    rw [map_mul, eval_mul, hp, evalEquivAlgHom, aeval_X]
    simp [linMap_apply_eq_sum e x i₂]

private lemma isPrime_vanishingIdeal_affineCone_image_map_linearEquiv {K ι₁ ι₂ : Type*} [Field K]
    [Finite ι₁] [Finite ι₂] (e : (ι₁ → K) ≃ₗ[K] (ι₂ → K)) (X : Set (ℙ K (ι₁ → K))) :
    (vanishingIdeal K (affineCone (Projectivization.map e.toLinearMap e.injective '' X))).IsPrime ↔
      (vanishingIdeal K (affineCone X)).IsPrime := by
  classical
  have := Fintype.ofFinite ι₁; have := Fintype.ofFinite ι₂
  have h1 : vanishingIdeal K
      (affineCone (Projectivization.map e.toLinearMap e.injective '' X)) =
      Ideal.comap (evalEquivAlgHom e.toLinearMap).toRingHom
        (vanishingIdeal K (affineCone X)) := by
    ext f
    simp only [Ideal.mem_comap, mem_vanishingIdeal_iff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      aeval_eq_eval, affineCone_image_map_linearEquiv, eval_evalEquivAlgHom]
    exact ⟨fun h v hv ↦ h (e v) ⟨v, hv, rfl⟩, by rintro h _ ⟨v, hv, rfl⟩; exact h v hv⟩
  have h2 : vanishingIdeal K (affineCone X) =
      Ideal.comap (evalEquivAlgHom e.symm.toLinearMap).toRingHom (vanishingIdeal K
        (affineCone (Projectivization.map e.toLinearMap e.injective '' X))) := by
    ext f
    simp only [Ideal.mem_comap, mem_vanishingIdeal_iff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      aeval_eq_eval, affineCone_image_map_linearEquiv, eval_evalEquivAlgHom]
    exact ⟨by rintro h _ ⟨v, hv, rfl⟩; simpa using h v hv,
      fun h v hv ↦ by simpa using h (e v) ⟨v, hv, rfl⟩⟩
  exact ⟨fun h ↦ h2 ▸ h.comap _, fun h ↦ h1 ▸ h.comap _⟩

private lemma veronese_param_cone_eq {K : Type*} [Field K] [CharZero K] :
    let ψ : Fin (TauCeti.veroneseDim 3 2) → MvPolynomial (Fin 2) K :=
      fun k ↦ ∏ i : Fin 3, (![1, MvPolynomial.X 0, MvPolynomial.X 1] i) ^
        TauCeti.veroneseExponent 3 2 k i
    affineCone (projZariskiClosure (Set.range (veronese (N := 3) K 2))) =
      MvPolynomial.zariskiClosure K
        (Set.range fun tu : K × (Fin 2 → K) ↦ fun k ↦ tu.1 * eval tu.2 (ψ k)) := by
  intro ψ
  have hev_ψ : ∀ (u : Fin 2 → K) (k : Fin (TauCeti.veroneseDim 3 2)),
      eval u (ψ k) = TauCeti.veroneseMonomials 2 ![1, u 0, u 1] k := fun u k ↦ by
    simp [ψ, TauCeti.veroneseMonomials_apply, Fin.prod_univ_three]
  rw [affineCone_projZariskiClosure]
  refine subset_antisymm ((MvPolynomial.zariskiClosure K).closure_min ?_
      ((MvPolynomial.zariskiClosure K).isClosed_closure _))
    ((MvPolynomial.zariskiClosure K).monotone ?_)
  · intro w hw; rw [mem_affineCone_iff] at hw
    rcases hw with rfl | ⟨hw, p, hp⟩
    · exact (MvPolynomial.zariskiClosure K).le_closure _ ⟨(0, 0), by ext k; simp⟩
    · induction p using Projectivization.ind with | h v hv =>
      rw [veronese_mk, eq_comm, mk_eq_mk_iff'] at hp; obtain ⟨c, hc⟩ := hp
      by_cases hv0 : v 0 = 0
      · rw [mem_zariskiClosure_iff]; intro f hf
        let qv : Fin (TauCeti.veroneseDim 3 2) → Polynomial K := fun k ↦
          Polynomial.C c * ∏ i : Fin 3,
            (![Polynomial.X, Polynomial.C (v 1), Polynomial.C (v 2)] i) ^
              TauCeti.veroneseExponent 3 2 k i
        have hevq : ∀ x : K, Polynomial.eval x (MvPolynomial.aeval qv f) =
            eval (fun k ↦ Polynomial.eval x (qv k)) f := fun x ↦ by
          simpa [AlgHom.comp_apply, aeval_eq_eval, Polynomial.coe_aeval_eq_eval] using
            AlgHom.congr_fun (comp_aeval qv (Polynomial.aeval x)) f
        have hq0 : MvPolynomial.aeval qv f = 0 := Polynomial.eq_zero_of_infinite_isRoot _
          ((Set.finite_singleton (0 : K)).infinite_compl.mono fun x hx ↦ by
            have hx0 : x ≠ 0 := hx
            rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hevq]
            have hpt : (fun k ↦ Polynomial.eval x (qv k)) =
                fun k ↦ (c * x ^ 2) * eval ![v 1 / x, v 2 / x] (ψ k) := by
              ext k; rw [hev_ψ]
              have hsm := TauCeti.veroneseMonomials_smul 2 x ![1, v 1 / x, v 2 / x]
              have hvx : x • ![1, v 1 / x, v 2 / x] = ![x, v 1, v 2] := by
                ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hx0]
              rw [hvx] at hsm; have hcon := congrFun hsm k
              simp only [qv, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
                Polynomial.eval_pow, Pi.smul_apply, smul_eq_mul] at hcon ⊢
              rw [show (![1, ![v 1 / x, v 2 / x] 0, ![v 1 / x, v 2 / x] 1] : Fin 3 → K) =
                ![1, v 1 / x, v 2 / x] from by ext i; fin_cases i <;> rfl]
              rw [mul_assoc, ← hcon, TauCeti.veroneseMonomials_apply]
              congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
              fin_cases i <;> simp
            rw [hpt]
            exact hf _ ⟨(c * x ^ 2, ![v 1 / x, v 2 / x]), rfl⟩)
        have hw_eq : w = fun k ↦ Polynomial.eval 0 (qv k) := by
          ext k; rw [← hc]
          simp only [Pi.smul_apply, smul_eq_mul, qv, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_prod, Polynomial.eval_pow, TauCeti.veroneseMonomials_apply]
          congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_; fin_cases i <;> simp [hv0]
        simpa [hw_eq, hq0] using (hevq 0).symm
      · refine (MvPolynomial.zariskiClosure K).le_closure _
          ⟨(c * v 0 ^ 2, ![v 1 / v 0, v 2 / v 0]), ?_⟩
        ext k; dsimp only; rw [hev_ψ, ← hc, Pi.smul_apply, smul_eq_mul]
        have hsm := TauCeti.veroneseMonomials_smul 2 (v 0) ![1, v 1 / v 0, v 2 / v 0]
        have hvx : v 0 • ![1, v 1 / v 0, v 2 / v 0] = v := by
          ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hv0]
        rw [hvx] at hsm
        have hcon := congrFun hsm k; simp only [Pi.smul_apply, smul_eq_mul] at hcon
        rw [show (![1, ![v 1 / v 0, v 2 / v 0] 0, ![v 1 / v 0, v 2 / v 0] 1] : Fin 3 → K) =
          ![1, v 1 / v 0, v 2 / v 0] from by ext i; fin_cases i <;> rfl, mul_assoc, ← hcon]
  · rintro _ ⟨⟨t, u⟩, rfl⟩; dsimp only
    have hfun : (fun k ↦ t * eval u (ψ k)) = t • TauCeti.veroneseMonomials 2 ![1, u 0, u 1] := by
      ext k; simp [hev_ψ]
    rw [hfun]
    exact smul_mem_affineCone t ((mem_affineCone_iff_mk_mem (TauCeti.veroneseMonomials_ne_zero 2
      (by intro h; simpa using congrFun h 0))).mpr ⟨mk K ![1, u 0, u 1]
        (by intro h; simpa using congrFun h 0), veronese_mk K 2 _ _⟩)

private lemma veronese_quadratic_taylor {K : Type*} [Field K] [CharZero K]
    (u₀ u₁ : Fin 2 → K) :
    let ψ : Fin (TauCeti.veroneseDim 3 2) → MvPolynomial (Fin 2) K :=
      fun k ↦ ∏ i : Fin 3, (![1, MvPolynomial.X 0, MvPolynomial.X 1] i) ^
        TauCeti.veroneseExponent 3 2 k i
    (fun k ↦ eval u₁ (ψ k)) = (fun k ↦ eval u₀ (ψ k)) +
      ((u₁ 0 - u₀ 0) / 2) •
        ((fun k ↦ eval u₀ (pderiv 0 (ψ k))) + fun k ↦ eval u₁ (pderiv 0 (ψ k))) +
      ((u₁ 1 - u₀ 1) / 2) •
        ((fun k ↦ eval u₀ (pderiv 1 (ψ k))) + fun k ↦ eval u₁ (pderiv 1 (ψ k))) := by
  intro ψ; ext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases fin3_sum_two_cases (TauCeti.veroneseExponent 3 2 k)
      (TauCeti.sum_veroneseExponent (N := 3) 2 k) with ⟨i, hi⟩ | ⟨i, j, hij, hij_eq⟩
  · fin_cases i <;> simp [ψ, hi, Fin.prod_univ_three, pderiv_X] <;> field_simp <;> ring
  · fin_cases i <;> fin_cases j <;>
      simp_all [ψ, Fin.prod_univ_three, pderiv_X] <;> field_simp <;> ring

private lemma finrank_paramAffineTangentSubspace_fin2_le {K ι : Type*} [Field K]
    (ψ : ι → MvPolynomial (Fin 2) K) (u : Fin 2 → K) :
    Module.finrank K ↥(paramAffineTangentSubspace ψ u) ≤ 3 := by
  rw [paramAffineTangentSubspace_def]
  let g : Fin 3 → ι → K :=
    ![fun k ↦ eval u (ψ k), fun k ↦ eval u (pderiv 0 (ψ k)), fun k ↦ eval u (pderiv 1 (ψ k))]
  have hle : Submodule.span K {fun k ↦ eval u (ψ k)} ⊔
      LinearMap.range (TauCeti.jacobiMatrixAt ψ u).mulVecLin ≤
      LinearMap.range (Fintype.linearCombination K g) := by
    rw [Fintype.range_linearCombination]
    refine sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.subset_span ⟨0, rfl⟩))) ?_
    rintro _ ⟨w, rfl⟩
    rw [show (TauCeti.jacobiMatrixAt ψ u).mulVecLin w = w 0 • g 1 + w 1 • g 2 by
      ext k; simp [g, Matrix.mulVec_eq_sum, TauCeti.jacobiMatrixAt_apply]]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  exact (Submodule.finrank_mono hle).trans ((LinearMap.finrank_range_le _).trans (by simp))

private lemma fin3_basis_triple (i₀ : Fin 3) :
    ∃ j₁ j₂ : Fin 3, j₁ ≠ i₀ ∧ j₂ ≠ i₀ ∧ j₁ ≠ j₂ ∧
      ∀ t : Fin 3, t = i₀ ∨ t = j₁ ∨ t = j₂ := by
  fin_cases i₀ <;> [exact ⟨1, 2, by decide⟩; exact ⟨0, 2, by decide⟩; exact ⟨0, 1, by decide⟩]

private lemma isSmoothPoint_range_veronese_three_two {K : Type*} [Field K] [CharZero K]
    (hirr : (vanishingIdeal K (affineCone (Set.range (veronese (N := 3) K 2)))).IsPrime)
    (hcone : affineConeDim K (Set.range (veronese (N := 3) K 2)) = 3)
    (x : ℙ K (Fin (TauCeti.veroneseDim 3 2) → K))
    (hx : x ∈ projZariskiClosure (Set.range (veronese (N := 3) K 2))) :
    IsSmoothPoint (projZariskiClosure (Set.range (veronese (N := 3) K 2))) x := by
  let X : Set (ℙ K (Fin (TauCeti.veroneseDim 3 2) → K)) := Set.range (veronese (N := 3) K 2)
  rw [projZariskiClosure_range_veronese (by decide)] at hx ⊢
  obtain ⟨p, rfl⟩ := hx
  induction p using Projectivization.ind with | h v hv =>
  rw [veronese_mk, isSmoothPoint_def]
  refine ⟨⟨mk K v hv, veronese_mk K 2 v hv⟩, le_antisymm ?_ ?_⟩
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv; simp only [Pi.zero_apply] at hi₀
    obtain ⟨j₁, j₂, hj1, hj2, hj12, ht⟩ := fin3_basis_triple i₀
    let idx : (Fin 3 → ℕ) → Fin (TauCeti.veroneseDim 3 2) := fun α ↦
      if h : ∑ i, α i = 2 then (TauCeti.veroneseExponentEquiv 3 2).symm ⟨α, h⟩ else 0
    have hidx : ∀ α (hα : ∑ i, α i = 2), TauCeti.veroneseExponent 3 2 (idx α) = α :=
      fun α hα ↦ by simp [idx, hα, TauCeti.veroneseExponent_veroneseExponentEquiv_symm]
    have hsum2 : ∀ a b : Fin 3, ∑ i : Fin 3, (Pi.single a 1 + Pi.single b 1 : Fin 3 → ℕ) i = 2 :=
      fun a b ↦ by fin_cases a <;> fin_cases b <;> decide
    let k0 := idx (Pi.single i₀ 2); let k1 := idx (Pi.single i₀ 1 + Pi.single j₁ 1)
    let k2 := idx (Pi.single i₀ 1 + Pi.single j₂ 1); let m1 := idx (Pi.single j₁ 2)
    let m2 := idx (Pi.single j₁ 1 + Pi.single j₂ 1); let m3 := idx (Pi.single j₂ 2)
    have hev_rel : ∀ a b c d : Fin (TauCeti.veroneseDim 3 2),
        TauCeti.veroneseExponent 3 2 a + TauCeti.veroneseExponent 3 2 b =
          TauCeti.veroneseExponent 3 2 c + TauCeti.veroneseExponent 3 2 d →
        ∀ w ∈ affineTangentSpace X (mk K (TauCeti.veroneseMonomials 2 v)
          (TauCeti.veroneseMonomials_ne_zero 2 hv)),
        TauCeti.veroneseMonomials 2 v a * w b + TauCeti.veroneseMonomials 2 v b * w a -
          TauCeti.veroneseMonomials 2 v c * w d -
          TauCeti.veroneseMonomials 2 v d * w c = 0 := fun a b c d hab w hw ↦ by
      let q : TauCeti.VeroneseRelationIndex 3 2 := ⟨((a, b), (c, d)), hab⟩
      have hrel_eq : TauCeti.veroneseRelation K 3 2 q =
          MvPolynomial.X a * MvPolynomial.X b - MvPolynomial.X c * MvPolynomial.X d :=
        MvPolynomial.funext fun y ↦ by simp [TauCeti.eval_veroneseRelation, q]
      have hmem : TauCeti.veroneseRelation K 3 2 q ∈ vanishingIdeal K (affineCone X) := by
        change TauCeti.veroneseRelation K 3 2 q ∈
          vanishingIdeal K (affineCone (Set.range (veronese (N := 3) K 2)))
        rw [range_veronese_eq_zeroLocus (by decide), mem_vanishingIdeal_iff]
        intro y hy; rw [mem_affineCone_iff] at hy
        rcases hy with rfl | ⟨hy, hyz⟩
        · rw [aeval_eq_eval, TauCeti.eval_veroneseRelation]; simp
        · simpa [aeval_eq_eval] using
            (mk_mem_zeroLocus_iff (TauCeti.isHomogeneous_veroneseRelation K 3 2) y hy).mp hyz q
      rw [affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq _
        (TauCeti.veroneseMonomials_ne_zero 2 hv) rfl,
        MvPolynomial.mem_zariskiTangentSubspace_iff] at hw
      have h0 := congrFun hw ⟨TauCeti.veroneseRelation K 3 2 q, hmem⟩
      have hterm : ∀ p q,
          (∑ k, eval (TauCeti.veroneseMonomials 2 v)
            (pderiv k (MvPolynomial.X p * MvPolynomial.X q)) * w k) =
            TauCeti.veroneseMonomials 2 v q * w p +
              TauCeti.veroneseMonomials 2 v p * w q := fun p q ↦ by
        simp only [pderiv_mul, map_add, map_mul, eval_X, add_mul]
        rw [Finset.sum_add_distrib]; simp [pderiv_X, Pi.single_apply, Finset.sum_ite_eq]
      simp only [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, Pi.zero_apply,
        hrel_eq, map_sub, sub_mul, Finset.sum_sub_distrib, hterm] at h0
      rw [← h0]; ring
    let L : ↥(affineTangentSpace X (mk K (TauCeti.veroneseMonomials 2 v)
        (TauCeti.veroneseMonomials_ne_zero 2 hv))) →ₗ[K] (Fin 3 → K) :=
      { toFun := fun w ↦ ![w.1 k0, w.1 k1, w.1 k2]
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
    have hk0v : TauCeti.veroneseMonomials 2 v k0 ≠ 0 := by
      rw [TauCeti.veroneseMonomials_apply, hidx _ (by simp),
        Finset.prod_eq_single i₀ (fun m _ hm ↦ by simp [hm]) (by simp)]
      simpa [Pi.single_apply] using pow_ne_zero 2 hi₀
    have hLinj : Function.Injective L := (LinearMap.ker_eq_bot).mp <| eq_bot_iff.mpr fun w hw ↦ by
      rw [LinearMap.mem_ker] at hw; rw [Submodule.mem_bot]
      have hw0 : w.1 k0 = 0 := congrFun hw 0
      have hw1 : w.1 k1 = 0 := congrFun hw 1
      have hw2 : w.1 k2 = 0 := congrFun hw 2
      have hkill : ∀ x y z, TauCeti.veroneseExponent 3 2 k0 + TauCeti.veroneseExponent 3 2 x =
          TauCeti.veroneseExponent 3 2 y + TauCeti.veroneseExponent 3 2 z →
          w.1 y = 0 → w.1 z = 0 → w.1 x = 0 := fun x y z hxy hy hz ↦ by
        have h := hev_rel k0 x y z hxy w.1 w.2
        rw [hw0, hy, hz] at h; simp only [mul_zero, add_zero, sub_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hk0v
      have hexp_eq : ∀ a b : Fin 3,
          (Pi.single i₀ 2 + (Pi.single a 1 + Pi.single b 1) : Fin 3 → ℕ) =
            (Pi.single i₀ 1 + Pi.single a 1) + (Pi.single i₀ 1 + Pi.single b 1) := fun a b ↦ by
        ext t; simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> omega
      have hsingle2 : ∀ a : Fin 3, (Pi.single a (2 : ℕ) : Fin 3 → ℕ) =
          Pi.single a (1 : ℕ) + Pi.single a (1 : ℕ) := fun a ↦ by
        ext t; simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> omega
      have hm1 : w.1 m1 = 0 := hkill m1 k1 k1 (by
        rw [hidx _ (by simp), hidx _ (by simp), hidx _ (hsum2 _ _), hsingle2 j₁]
        exact hexp_eq j₁ j₁) hw1 hw1
      have hm2 : w.1 m2 = 0 := hkill m2 k1 k2 (by
        rw [hidx _ (by simp), hidx _ (hsum2 _ _), hidx _ (hsum2 _ _), hidx _ (hsum2 _ _)]
        exact hexp_eq j₁ j₂) hw1 hw2
      have hm3 : w.1 m3 = 0 := hkill m3 k2 k2 (by
        rw [hidx _ (by simp), hidx _ (by simp), hidx _ (hsum2 _ _), hsingle2 j₂]
        exact hexp_eq j₂ j₂) hw2 hw2
      apply Subtype.ext; ext k
      have heq : ∀ β (hβ : ∑ i, β i = 2), TauCeti.veroneseExponent 3 2 k = β → k = idx β :=
        fun β hβ hab ↦ by
          simpa [idx, hβ] using TauCeti.veroneseExponent_injective 2
            (hab.trans (TauCeti.veroneseExponent_veroneseExponentEquiv_symm ⟨β, hβ⟩).symm)
      rcases fin3_sum_two_cases (TauCeti.veroneseExponent 3 2 k)
          (TauCeti.sum_veroneseExponent (N := 3) 2 k) with ⟨t, ht_eq⟩ | ⟨a, b, hab, hab_eq⟩
      · rcases ht t with rfl | rfl | rfl
        exacts [(heq _ (by simp) ht_eq) ▸ hw0, (heq _ (by simp) ht_eq) ▸ hm1,
          (heq _ (by simp) ht_eq) ▸ hm3]
      · rcases ht a with rfl | rfl | rfl <;> rcases ht b with rfl | rfl | rfl
        all_goals try exact (hab rfl).elim
        exacts [(heq _ (hsum2 _ _) hab_eq) ▸ hw1, (heq _ (hsum2 _ _) hab_eq) ▸ hw2,
          (heq _ (hsum2 _ _) (hab_eq.trans (add_comm _ _))) ▸ hw1, (heq _ (hsum2 _ _) hab_eq) ▸ hm2,
          (heq _ (hsum2 _ _) (hab_eq.trans (add_comm _ _))) ▸ hw2,
          (heq _ (hsum2 _ _) (hab_eq.trans (add_comm _ _))) ▸ hm2]
    exact (L.finrank_le_finrank_of_injective hLinj).trans (by simp [hcone])
  · rw [← affineConeDim_projZariskiClosure, projZariskiClosure_range_veronese (by decide)]
    exact affineConeDim_le_finrank_affineTangentSpace_of_isPrime hirr
      (subset_projZariskiClosure _ ⟨mk K v hv, veronese_mk K 2 v hv⟩)

private lemma range_veronese_basic_props {K : Type*} [Field K] [CharZero K] :
    let X : Set (ℙ K (Fin (TauCeti.veroneseDim 3 2) → K)) := Set.range (veronese (N := 3) K 2)
    X.Nonempty ∧ (vanishingIdeal K (affineCone X)).IsPrime ∧ IsNondegenerate X ∧
      projDim K X = 2 ∧ (∀ x ∈ projZariskiClosure X, IsSmoothPoint (projZariskiClosure X) x) ∧
      IsSecantDefective K 2 X ∧ projDim K (secantVariety 2 X) < 5 := by
  intro X
  let ψ : Fin (TauCeti.veroneseDim 3 2) → MvPolynomial (Fin 2) K :=
    fun k ↦ ∏ i : Fin 3, (![1, MvPolynomial.X 0, MvPolynomial.X 1] i) ^
      TauCeti.veroneseExponent 3 2 k i
  have hparam : affineCone (projZariskiClosure X) = MvPolynomial.zariskiClosure K
      (Set.range fun tu : K × (Fin 2 → K) ↦ fun k ↦ tu.1 * eval tu.2 (ψ k)) :=
    veronese_param_cone_eq
  have hXne : X.Nonempty := ⟨veronese (N := 3) K 2 (mk K ![1, 0, 0]
    (by intro h; simpa using congrFun h 0)), ⟨_, rfl⟩⟩
  have hirr : (vanishingIdeal K (affineCone X)).IsPrime :=
    isPrime_vanishingIdeal_affineCone_of_param hparam
  have hND : IsNondegenerate X := isNondegenerate_range_veronese_three_two
  have hcone : affineConeDim K X = 3 := by
    have h1 := terracini_affineConeDim_eq_sSup hparam 1
    simp only [secantVariety_one, affineConeDim_projZariskiClosure] at h1
    rw [h1]; refine le_antisymm (csSup_le ⟨_, ⟨fun _ _ ↦ 0, rfl⟩⟩ ?_) ?_
    · rintro _ ⟨u, rfl⟩; rw [ciSup_unique]; exact finrank_paramAffineTangentSubspace_fin2_le ψ (u 0)
    · have hbd : BddAbove {r : ℕ | ∃ u : Fin 1 → Fin 2 → K,
          Module.finrank K ↥(⨆ j : Fin 1, paramAffineTangentSubspace ψ (u j)) = r} :=
        ⟨TauCeti.veroneseDim 3 2, by
          rintro _ ⟨u, rfl⟩
          simpa using Submodule.finrank_le (⨆ j : Fin 1, paramAffineTangentSubspace ψ (u j))⟩
      refine le_trans ?_ (le_csSup hbd ⟨fun _ ↦ (0 : Fin 2 → K), rfl⟩)
      rw [ciSup_unique (s := fun _ : Fin 1 ↦ paramAffineTangentSubspace ψ 0)]
      let k0 : Fin (TauCeti.veroneseDim 3 2) :=
        (TauCeti.veroneseExponentEquiv 3 2).symm ⟨![2, 0, 0], by decide⟩
      let k1 : Fin (TauCeti.veroneseDim 3 2) :=
        (TauCeti.veroneseExponentEquiv 3 2).symm ⟨![1, 1, 0], by decide⟩
      let k2 : Fin (TauCeti.veroneseDim 3 2) :=
        (TauCeti.veroneseExponentEquiv 3 2).symm ⟨![1, 0, 1], by decide⟩
      let b : Fin 3 → Fin (TauCeti.veroneseDim 3 2) → K :=
        ![fun k ↦ eval 0 (ψ k), fun k ↦ eval 0 (pderiv 0 (ψ k)),
          fun k ↦ eval 0 (pderiv 1 (ψ k))]
      have hb0 : b 0 k0 = 1 ∧ b 0 k1 = 0 ∧ b 0 k2 = 0 := by
        simp [b, ψ, k0, k1, k2, Fin.prod_univ_three,
          TauCeti.veroneseExponent_veroneseExponentEquiv_symm]
      have hb1 : b 1 k0 = 0 ∧ b 1 k1 = 1 ∧ b 1 k2 = 0 := by
        simp [b, ψ, k0, k1, k2, Fin.prod_univ_three,
          TauCeti.veroneseExponent_veroneseExponentEquiv_symm, pderiv_X]
      have hb2 : b 2 k0 = 0 ∧ b 2 k1 = 0 ∧ b 2 k2 = 1 := by
        simp [b, ψ, k0, k1, k2, Fin.prod_univ_three,
          TauCeti.veroneseExponent_veroneseExponentEquiv_symm, pderiv_X]
      have hli : LinearIndependent K b := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
        have e0 := congrFun hg k0; have e1 := congrFun hg k1; have e2 := congrFun hg k2
        simp only [Fin.sum_univ_three, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          hb0, hb1, hb2, mul_one, mul_zero, add_zero, zero_add] at e0 e1 e2
        intro a; fin_cases a <;> assumption
      have hle : Submodule.span K (Set.range b) ≤ paramAffineTangentSubspace ψ 0 :=
        Submodule.span_le.mpr fun _ ⟨a, ha⟩ ↦ ha ▸ by
          fin_cases a
          · exact eval_mem_paramAffineTangentSubspace ψ 0
          · exact range_jacobiMatrixAt_le_paramAffineTangentSubspace ψ 0 ⟨![1, 0], by
              ext k; simp [b, Matrix.mulVec_eq_sum, TauCeti.jacobiMatrixAt_apply]⟩
          · exact range_jacobiMatrixAt_le_paramAffineTangentSubspace ψ 0 ⟨![0, 1], by
              ext k; simp [b, Matrix.mulVec_eq_sum, TauCeti.jacobiMatrixAt_apply]⟩
      refine le_trans ?_ (Submodule.finrank_mono hle)
      rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hpdim : projDim K X = 2 := by simp [projDim_def, hcone]
  have hsmooth : ∀ x ∈ projZariskiClosure X, IsSmoothPoint (projZariskiClosure X) x :=
    isSmoothPoint_range_veronese_three_two hirr hcone
  have hsec_le : affineConeDim K (secantVariety 2 X) ≤ 5 := by
    rw [terracini_affineConeDim_eq_sSup hparam 2]
    refine csSup_le ⟨_, ⟨fun _ _ ↦ 0, rfl⟩⟩ ?_; rintro _ ⟨u, rfl⟩
    let gens : Fin 5 → Fin (TauCeti.veroneseDim 3 2) → K :=
      ![fun k ↦ eval (u 0) (ψ k), fun k ↦ eval (u 0) (pderiv 0 (ψ k)),
        fun k ↦ eval (u 0) (pderiv 1 (ψ k)), fun k ↦ eval (u 1) (pderiv 0 (ψ k)),
        fun k ↦ eval (u 1) (pderiv 1 (ψ k))]
    have hmem : ∀ a : Fin 5, gens a ∈ Submodule.span K (Set.range gens) :=
      fun a ↦ Submodule.subset_span ⟨a, rfl⟩
    have hjac : ∀ (v : Fin 2 → K) (a b : Fin 5), (fun k ↦ eval v (pderiv 0 (ψ k))) = gens a →
        (fun k ↦ eval v (pderiv 1 (ψ k))) = gens b →
        LinearMap.range (TauCeti.jacobiMatrixAt ψ v).mulVecLin ≤
          Submodule.span K (Set.range gens) := fun v a b ha hb _ ⟨w, hw⟩ ↦ hw ▸ by
      rw [show (TauCeti.jacobiMatrixAt ψ v).mulVecLin w = w 0 • gens a + w 1 • gens b by
        ext k; simp [← ha, ← hb, Matrix.mulVec_eq_sum, TauCeti.jacobiMatrixAt_apply]]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem a)) (Submodule.smul_mem _ _ (hmem b))
    have hle : ⨆ j : Fin 2, paramAffineTangentSubspace ψ (u j) ≤
        Submodule.span K (Set.range gens) := iSup_le fun j ↦ by
      rw [paramAffineTangentSubspace_def, sup_le_iff, Submodule.span_le, Set.singleton_subset_iff]
      fin_cases j
      · exact ⟨hmem 0, hjac (u 0) 1 2 rfl rfl⟩
      · refine ⟨?_, hjac (u 1) 3 4 rfl rfl⟩
        change (fun k ↦ eval (u 1) (ψ k)) ∈ Submodule.span K (Set.range gens)
        rw [veronese_quadratic_taylor (u 0) (u 1)]
        exact Submodule.add_mem _ (Submodule.add_mem _ (hmem 0)
          (Submodule.smul_mem _ _ (Submodule.add_mem _ (hmem 1) (hmem 3))))
          (Submodule.smul_mem _ _ (Submodule.add_mem _ (hmem 2) (hmem 4)))
    rw [← Fintype.range_linearCombination] at hle
    exact (Submodule.finrank_mono hle).trans ((LinearMap.finrank_range_le _).trans (by simp))
  have hlt5 : projDim K (secantVariety 2 X) < 5 := by rw [projDim_def]; omega
  refine ⟨hXne, hirr, hND, hpdim, hsmooth, ?_, hlt5⟩
  rw [isSecantDefective_def, hpdim, expectedSecantDim_def]
  simp [veroneseDim_three_two_eq_six, hlt5]

private lemma veronese_satisfies_severi_aux {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : n = TauCeti.veroneseDim 3 2)
    (e : (Fin (TauCeti.veroneseDim 3 2) → K) ≃ₗ[K] (Fin n → K)) :
    let S : Set (ℙ K (Fin n → K)) :=
      Projectivization.map e.toLinearMap e.injective '' Set.range (veronese (N := 3) K 2)
    S.Nonempty ∧ (vanishingIdeal K (affineCone S)).IsPrime ∧ IsNondegenerate S ∧
      projDim K S = 2 ∧
      (∀ x ∈ projZariskiClosure S, IsSmoothPoint (projZariskiClosure S) x) ∧
      projDim K (secantVariety 2 S) < 5 ∧ IsSecantDefective K 2 S ∧
      projZariskiClosure S = S := by
  subst hn; intro S
  obtain ⟨hXne, hirr, hND, hpdim, hsmooth, _, hlt5⟩ := range_veronese_basic_props (K := K)
  have hpzcS : projZariskiClosure S = S := by
    rw [projZariskiClosure_image_map_linearEquiv, projZariskiClosure_range_veronese (by decide)]
  have hS_pdim : projDim K S = 2 := by rw [projDim_image_map_linearEquiv, hpdim]
  have hS_sec5 : projDim K (secantVariety 2 S) < 5 := by
    rw [secantVariety_image_map_linearEquiv, projDim_image_map_linearEquiv]; exact hlt5
  refine ⟨hXne.image _,
    (isPrime_vanishingIdeal_affineCone_image_map_linearEquiv e _).mpr hirr,
    (isNondegenerate_image_map_linearEquiv e _).mpr hND, hS_pdim, fun x hx ↦ ?_, hS_sec5, ?_,
    hpzcS⟩
  · rw [hpzcS] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    rw [isSmoothPoint_image_map_linearEquiv]
    exact (projZariskiClosure_range_veronese (K := K) (N := 3) (d := 2) (by decide)) ▸
      hsmooth y (subset_projZariskiClosure _ hy)
  · rw [isSecantDefective_def, hS_pdim, expectedSecantDim_def]
    simp [veroneseDim_three_two_eq_six, hS_sec5]

/-- **Veronese base case and joint satisfiability**: over any field $K$ of characteristic zero,
the image $S = \mathrm{map}(e)(\nu_2(\mathbb{P}^2)) \subseteq \mathbb{P}^5_K$ under any linear
equivalence $e : K^{\mathrm{veroneseDim}(3,2)} \simeq K^6$ satisfies all hypotheses of
`severi_secant_classification` (nonempty, prime affine-cone ideal, nondegenerate, projective
dimension $2$, everywhere-smooth closure, and $2$-secant defective in $\mathbb{P}^5$) as well as
its projective-equivalence conclusion under standard Lean axioms. -/
theorem veronese_satisfies_severi_hypotheses {K : Type*} [Field K] [CharZero K]
    (e : (Fin (TauCeti.veroneseDim 3 2) → K) ≃ₗ[K] (Fin 6 → K)) :
    let S : Set (ℙ K (Fin 6 → K)) :=
      Projectivization.map e.toLinearMap e.injective '' Set.range (veronese (N := 3) K 2)
    S.Nonempty ∧ (vanishingIdeal K (affineCone S)).IsPrime ∧ IsNondegenerate S ∧
      projDim K S = 2 ∧
      (∀ x ∈ projZariskiClosure S, IsSmoothPoint (projZariskiClosure S) x) ∧
      IsSecantDefectiveSurfaceInP5 K S ∧
      ∃ e' : (Fin (TauCeti.veroneseDim 3 2) → K) ≃ₗ[K] (Fin 6 → K), projZariskiClosure S =
        Projectivization.map e'.toLinearMap e'.injective '' Set.range (veronese (N := 3) K 2) := by
  intro S
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    veronese_satisfies_severi_aux veroneseDim_three_two_eq_six.symm e
  exact ⟨h1, h2, h3, h4, h5, ⟨h7, h6⟩, e, h8⟩

private lemma coeff_one_aeval_line {K ι : Type*} [CommRing K] [Fintype ι]
    (a v : ι → K) (f : MvPolynomial ι K) :
    (MvPolynomial.aeval (fun i ↦ Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) f).coeff
        1 =
      ∑ i : ι, eval a (pderiv i f) * v i := by
  classical
  have h0 : ∀ g : MvPolynomial ι K,
      (MvPolynomial.aeval
        (fun i ↦ Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) g).coeff 0 =
        eval a g := fun g ↦ by
    induction g using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp => simp [Polynomial.mul_coeff_zero, hp]
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
      mul_comm (Polynomial.C (v j)) Polynomial.X, ← mul_assoc, Polynomial.coeff_mul_C,
      Polynomial.coeff_mul_X, h0 p, hp, Finset.sum_mul]
    simp only [pderiv_mul, map_add, map_mul, eval_X, add_mul]
    rw [Finset.sum_add_distrib]
    simp only [pderiv_X, Pi.single_apply, MonoidWithZeroHom.map_ite_one_zero, mul_ite, mul_one,
      mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, add_left_inj]
    congr 1; ext x; ring

private lemma sum_pderiv_mul_eq_zero_of_infinite_line {K ι : Type*} [Field K] [Fintype ι]
    {A : Set (ι → K)} {a v : ι → K}
    (hinf : Set.Infinite {s : K | (fun i ↦ a i + v i * s) ∈ A})
    {f : MvPolynomial ι K} (hf : f ∈ vanishingIdeal K A) :
    ∑ i : ι, eval a (pderiv i f) * v i = 0 := by
  let g : ι → Polynomial K := fun i ↦ Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X
  have hg0 : MvPolynomial.aeval g f = 0 := Polynomial.eq_zero_of_infinite_isRoot _
    (hinf.mono fun s hs ↦ by
      have hev := AlgHom.congr_fun (comp_aeval g (Polynomial.aeval s)) f
      simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval, aeval_eq_eval, g,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X] at hev
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hev]
      simpa [aeval_eq_eval] using mem_vanishingIdeal_iff.mp hf _ hs)
  have hc1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hg0
  rwa [Polynomial.coeff_zero, coeff_one_aeval_line] at hc1

/-- **Sharpness witness dropping nondegeneracy**: over any infinite field $K$, the coordinate
plane $S = \{[x_0 : x_1 : x_2 : 0 : 0 : 0]\} \subset \mathbb{P}^5_K$ satisfies all hypotheses of
`severi_secant_classification` except `IsNondegenerate S`, and its closure is not projectively
equivalent to the quadratic Veronese surface. -/
theorem not_veronese_plane_in_P5 {K : Type*} [Field K] [Infinite K] :
    let S : Set (ℙ K (Fin 6 → K)) :=
      {x | x.rep 3 = 0 ∧ x.rep 4 = 0 ∧ x.rep 5 = 0}
    S.Nonempty ∧ (vanishingIdeal K (affineCone S)).IsPrime ∧ projDim K S = 2 ∧
      (∀ x ∈ projZariskiClosure S, IsSmoothPoint (projZariskiClosure S) x) ∧
      IsSecantDefectiveSurfaceInP5 K S ∧ ¬ IsNondegenerate S ∧
      ¬ ∃ e : (Fin (TauCeti.veroneseDim 3 2) → K) ≃ₗ[K] (Fin 6 → K), projZariskiClosure S =
        Projectivization.map e.toLinearMap e.injective '' Set.range (veronese (N := 3) K 2) := by
  intro S
  let L : (Fin 3 → K) →ₗ[K] (Fin 6 → K) :=
    { toFun := fun u ↦ ![u 0, u 1, u 2, 0, 0, 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  have hLinj : Function.Injective L := fun u v h ↦ by
    ext i; fin_cases i <;> [exact congrFun h 0; exact congrFun h 1; exact congrFun h 2]
  have hscale : ∀ {u w : Fin 6 → K} (hu : u ≠ 0) (hw : w ≠ 0), mk K u hu = mk K w hw →
      (u 3 = 0 ∧ u 4 = 0 ∧ u 5 = 0) → w 3 = 0 ∧ w 4 = 0 ∧ w 5 = 0 := by
    intro u w hu hw hmk hu0
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K _ _ hu hw).mp hmk
    have hc0 : c ≠ 0 := by rintro rfl; exact hu (by simpa using hc.symm)
    have hcomp : ∀ i, c * w i = u i := fun i ↦ by simpa using congrFun hc i
    exact ⟨(mul_eq_zero.mp ((hcomp 3).trans hu0.1)).resolve_left hc0,
      (mul_eq_zero.mp ((hcomp 4).trans hu0.2.1)).resolve_left hc0,
      (mul_eq_zero.mp ((hcomp 5).trans hu0.2.2)).resolve_left hc0⟩
  have hcone_S : affineCone S = {v : Fin 6 → K | v 3 = 0 ∧ v 4 = 0 ∧ v 5 = 0} := by
    classical
    ext v; rw [mem_affineCone_iff]
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · rcases hv with rfl | ⟨hv, hx⟩
      · simp
      · exact hscale (mk K v hv).rep_ne_zero hv (mk_rep _) hx
    · exact if hv0 : v = 0 then Or.inl hv0 else Or.inr ⟨hv0,
        hscale hv0 (mk K v hv0).rep_ne_zero (mk_rep _).symm hv⟩
  have hS_ne : S.Nonempty := ⟨mk K (L ![1, 0, 0]) (by intro h; simpa [L] using congrFun h 0),
    (mem_affineCone_iff_mk_mem _).mp (by rw [hcone_S]; simp [L])⟩
  let π : MvPolynomial (Fin 6) K →ₐ[K] MvPolynomial (Fin 3) K :=
    aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0, 0, 0]
  have hcomp : ∀ (f : MvPolynomial (Fin 6) K) (u : Fin 3 → K), eval u (π f) = eval (L u) f :=
    fun f u ↦ by
      induction f using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => rw [map_mul, aeval_X, eval_mul, hp]; fin_cases i <;> simp [L]
  have hker : vanishingIdeal K (affineCone S) = RingHom.ker π.toRingHom := by
    ext f; rw [mem_vanishingIdeal_iff, RingHom.mem_ker]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_eq_eval]
    constructor
    · intro h; apply MvPolynomial.funext; intro u; rw [hcomp f u]
      exact h (L u) (by rw [hcone_S]; simp [L])
    · intro hf v hv; rw [hcone_S] at hv
      have hvL : v = L ![v 0, v 1, v 2] := by ext i; fin_cases i <;> simp [L, hv.1, hv.2.1, hv.2.2]
      rw [hvL, ← hcomp f, hf, map_zero]
  have hirr : (vanishingIdeal K (affineCone S)).IsPrime := hker ▸ RingHom.ker_isPrime _
  have hsurj : Function.Surjective π := fun p ↦ by
    refine ⟨aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2] p, ?_⟩
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, aeval_X, map_mul, hp]; fin_cases i <;> simp [π]
  have hcdim : affineConeDim K S = 3 := by
    have hq := ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj)
    rw [← hker, ringKrullDim_quotient_vanishingIdeal_affineCone,
      TauCeti.ringKrullDim_eq_toNat_trdeg K (MvPolynomial (Fin 3) K), trdeg_of_isDomain] at hq
    exact_mod_cast (by simpa using hq :
      (affineConeDim K S : WithBot ℕ∞) = ((3 : ℕ) : WithBot ℕ∞))
  have hpdim : projDim K S = 2 := by simp [projDim_def, hcdim]
  have hX : ∀ i : Fin 6, i = 3 ∨ i = 4 ∨ i = 5 →
      (MvPolynomial.X i : MvPolynomial (Fin 6) K) ∈ vanishingIdeal K (affineCone S) :=
    fun i hi ↦ by rw [hker, RingHom.mem_ker]; rcases hi with rfl | rfl | rfl <;> simp [π]
  have hpzc_S : projZariskiClosure S = S := subset_antisymm (fun x hx ↦ by
    rw [← x.mk_rep, mk_mem_projZariskiClosure_iff, mem_zariskiClosure_iff] at hx
    exact ⟨by simpa [aeval_eq_eval] using hx _ (hX 3 (Or.inl rfl)),
      by simpa [aeval_eq_eval] using hx _ (hX 4 (Or.inr (Or.inl rfl))),
      by simpa [aeval_eq_eval] using hx _ (hX 5 (Or.inr (Or.inr rfl)))⟩)
    (subset_projZariskiClosure _)
  have hsmooth : ∀ x ∈ projZariskiClosure S, IsSmoothPoint (projZariskiClosure S) x := by
    intro x hx; rw [hpzc_S] at hx ⊢; rw [isSmoothPoint_def]; refine ⟨hx, ?_⟩
    have htan : affineTangentSpace S x = LinearMap.range L := le_antisymm
      (fun w hw ↦ by
        rw [mem_affineTangentSpace_iff] at hw
        have hX0 : ∀ i : Fin 6, i = 3 ∨ i = 4 ∨ i = 5 → w i = 0 := fun i hi ↦ by
          simpa [pderiv_X, Pi.single_apply, Finset.sum_ite_eq'] using hw _ (hX i hi)
        exact ⟨![w 0, w 1, w 2], by
          ext i; fin_cases i <;>
            simp [L, hX0 3 (Or.inl rfl), hX0 4 (Or.inr (Or.inl rfl)), hX0 5 (Or.inr (Or.inr rfl))]⟩)
      (by rintro _ ⟨u, rfl⟩; rw [mem_affineTangentSpace_iff]; intro f hf
          exact sum_pderiv_mul_eq_zero_of_infinite_line
            ((Set.infinite_univ (α := K)).mono fun t _ ↦ by
              rw [Set.mem_ofPred_eq, hcone_S]; simp [L, hx.1, hx.2.1, hx.2.2]) hf)
    rw [htan, hcdim, LinearMap.finrank_range_of_inj hLinj, Module.finrank_fin_fun]
  have hsec_eq : secantVariety 2 S = S := subset_antisymm (by
    rw [secantVariety_def, ← hpzc_S]; exact projZariskiClosure_mono fun x hx ↦ by
      have hm := rep_mem_affineCone_iff.mpr hx
      rw [affineCone_secantLocus_eq_range_sum] at hm; obtain ⟨v, hv, hsum⟩ := hm
      simp only [hpzc_S, hcone_S] at hv
      exact rep_mem_affineCone_iff.mp (by
        rw [hcone_S, hsum, Fin.sum_univ_two]
        simp [(hv 0).1, (hv 1).1, (hv 0).2.1, (hv 1).2.1, (hv 0).2.2, (hv 1).2.2]))
    (subset_secantVariety (by decide) S)
  have hsec : IsSecantDefectiveSurfaceInP5 K S := by
    have hlt5 : projDim K (secantVariety 2 S) < 5 := by rw [hsec_eq, hpdim]; omega
    exact ⟨(isSecantDefective_def (K := K) 2 S).mpr
      (by rw [hpdim, expectedSecantDim_def]; simp [hlt5]), hlt5⟩
  have hnotND : ¬ IsNondegenerate S := fun hND ↦ by
    rw [isNondegenerate_def, Subspace.span_eq_projectivization_iSup] at hND
    have htop := Submodule.projectivization.injective
      (hND.trans Submodule.projectivization.map_top.symm)
    have hle : (⨆ p ∈ S, p.submodule) ≤ LinearMap.range L := iSup₂_le fun p hp ↦ by
      rw [p.submodule_eq, Submodule.span_le, Set.singleton_subset_iff]
      exact ⟨![p.rep 0, p.rep 1, p.rep 2], by ext i; fin_cases i <;> simp [L, hp.1, hp.2.1, hp.2.2]⟩
    obtain ⟨u, hu⟩ := hle (htop.symm ▸ Submodule.mem_top :
      (Pi.single 3 (1 : K) : Fin 6 → K) ∈ ⨆ p ∈ S, p.submodule)
    have h3 := congrFun hu 3; simp [L] at h3
  refine ⟨hS_ne, hirr, hpdim, hsmooth, hsec, hnotND, ?_⟩
  rintro ⟨e, he⟩; rw [hpzc_S] at he
  exact hnotND (he ▸ (isNondegenerate_image_map_linearEquiv e _).mpr
    isNondegenerate_range_veronese_three_two)

/-- **Sharpness witness dropping smoothness**: over any field $K$ of characteristic zero, the
affine chart $S = \{[1 : u_0 : u_0^2 : u_0^3 : u_0^4 : u_1]\} \subset \mathbb{P}^5_K$ of the
projective cone over the rational normal quartic curve satisfies all hypotheses of
`severi_secant_classification` except everywhere-smoothness (failing smoothness at the cone vertex
$[0 : 0 : 0 : 0 : 0 : 1] \in \overline{S}$), and its closure is not projectively equivalent to
the quadratic Veronese surface. -/
theorem not_veronese_quarticCone_in_P5 {K : Type*} [Field K] [CharZero K] :
    let ψ : Fin 6 → MvPolynomial (Fin 2) K :=
      ![1, MvPolynomial.X 0, MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 ^ 3,
        MvPolynomial.X 0 ^ 4, MvPolynomial.X 1]
    let S : Set (ℙ K (Fin 6 → K)) :=
      Set.range fun u : Fin 2 → K ↦
        mk K (fun i ↦ eval u (ψ i)) (by intro h; simpa [ψ] using congrFun h 0)
    S.Nonempty ∧ (vanishingIdeal K (affineCone S)).IsPrime ∧ IsNondegenerate S ∧
      projDim K S = 2 ∧
      (¬ ∀ x ∈ projZariskiClosure S, IsSmoothPoint (projZariskiClosure S) x) ∧
      IsSecantDefectiveSurfaceInP5 K S ∧
      ¬ ∃ e : (Fin (TauCeti.veroneseDim 3 2) → K) ≃ₗ[K] (Fin 6 → K), projZariskiClosure S =
        Projectivization.map e.toLinearMap e.injective '' Set.range (veronese (N := 3) K 2) := by
  intro ψ S
  have hcone_eq : affineCone S =
      Set.range fun tu : K × (Fin 2 → K) ↦ fun i ↦ tu.1 * eval tu.2 (ψ i) := by
    ext w; rw [mem_affineCone_iff]; constructor
    · rintro (rfl | ⟨hw, u, hu⟩)
      · exact ⟨(0, 0), by ext i; simp⟩
      · obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K (fun i ↦ eval u (ψ i)) w _ hw).mp hu
        have hc0 : c ≠ 0 := fun h ↦ by simpa [ψ, h] using congrFun hc 0
        refine ⟨(c⁻¹, u), funext fun i ↦ ?_⟩
        dsimp only; rw [← congrFun hc i, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hc0, one_mul]
    · rintro ⟨⟨t, u⟩, rfl⟩; by_cases ht : t = 0
      · subst ht; exact Or.inl (by ext i; simp)
      · refine Or.inr ⟨fun h ↦ ht (by simpa [ψ] using congrFun h 0), u, ?_⟩
        rw [eq_comm, mk_eq_mk_iff']; exact ⟨t, rfl⟩
  have hparam : affineCone (projZariskiClosure S) = MvPolynomial.zariskiClosure K
      (Set.range fun tu : K × (Fin 2 → K) ↦ fun i ↦ tu.1 * eval tu.2 (ψ i)) :=
    affineCone_projZariskiClosure S ▸ hcone_eq ▸ rfl
  have hS_ne : S.Nonempty := ⟨_, ⟨0, rfl⟩⟩
  have hirr : (vanishingIdeal K (affineCone S)).IsPrime :=
    isPrime_vanishingIdeal_affineCone_of_param hparam
  have htop_of_mem : ∀ M : Submodule K (Fin 6 → K),
      (∀ u₀ u₁ : K, (![1, u₀, u₀ ^ 2, u₀ ^ 3, u₀ ^ 4, u₁] : Fin 6 → K) ∈ M) → M = ⊤ := by
    intro M hM
    let f : K → Fin 6 → K := fun t ↦ ![1, t, t ^ 2, t ^ 3, t ^ 4, 0]
    have hf : ∀ t, f t ∈ M := fun t ↦ hM t 0
    let o (t : K) : Fin 6 → K := (1 / 2 : K) • (f t - f (-t))
    let q (t : K) : Fin 6 → K := (1 / 2 : K) • (f t + f (-t)) - f 0
    have ho : ∀ t, o t ∈ M := fun t ↦ M.smul_mem _ (M.sub_mem (hf t) (hf (-t)))
    have hq : ∀ t, q t ∈ M := fun t ↦ M.sub_mem (M.smul_mem _ (M.add_mem (hf t) (hf (-t)))) (hf 0)
    have he0 : Pi.single 0 (1 : K) ∈ M := by
      convert hf 0; ext i; fin_cases i <;> simp [f]
    have he5 : Pi.single 5 (1 : K) ∈ M := by
      convert M.sub_mem (hM 0 1) (hf 0); ext i; fin_cases i <;> simp [f]
    have he3 : Pi.single 3 (1 : K) ∈ M := by
      convert M.smul_mem (1 / 6 : K) (M.sub_mem (ho 2) (M.smul_mem (2 : K) (ho 1)))
      ext i; fin_cases i <;> simp [o, f] <;> norm_num
    have he1 : Pi.single 1 (1 : K) ∈ M := by
      convert M.sub_mem (ho 1) he3; ext i; fin_cases i <;> simp [o, f] <;> norm_num
    have he4 : Pi.single 4 (1 : K) ∈ M := by
      convert M.smul_mem (1 / 12 : K) (M.sub_mem (hq 2) (M.smul_mem (4 : K) (hq 1)))
      ext i; fin_cases i <;> simp [q, f] <;> norm_num
    have he2 : Pi.single 2 (1 : K) ∈ M := by
      convert M.sub_mem (hq 1) he4; ext i; fin_cases i <;> simp [q, f] <;> norm_num
    rw [eq_top_iff]; intro w _
    rw [show w = ∑ i : Fin 6, w i • Pi.single i (1 : K) by
      ext i; simp [Finset.sum_apply, Pi.single_apply]]
    refine M.sum_mem fun i _ ↦ M.smul_mem _ ?_; fin_cases i <;> assumption
  have hND : IsNondegenerate S := by
    rw [isNondegenerate_def, Subspace.span_eq_projectivization_iSup]
    have htop : (⨆ p ∈ S, p.submodule) = ⊤ := htop_of_mem _ fun u₀ u₁ ↦ by
      have hm : mk K (fun i ↦ eval ![u₀, u₁] (ψ i))
          (by intro h; simpa [ψ] using congrFun h 0) ∈ S := ⟨![u₀, u₁], rfl⟩
      have hmem := le_iSup₂ (f := fun p (_ : p ∈ S) ↦ p.submodule) _ hm
        (by rw [submodule_mk]; exact Submodule.subset_span rfl)
      rwa [show (fun i ↦ eval ![u₀, u₁] (ψ i)) = ![1, u₀, u₀ ^ 2, u₀ ^ 3, u₀ ^ 4, u₁] from by
        ext i; fin_cases i <;> simp [ψ]] at hmem
    rw [htop, Submodule.projectivization.map_top]
  have hcone : affineConeDim K S = 3 := by
    have h1 := terracini_affineConeDim_eq_sSup hparam 1
    simp only [secantVariety_one, affineConeDim_projZariskiClosure] at h1
    rw [h1]; refine le_antisymm (csSup_le ⟨_, ⟨fun _ _ ↦ 0, rfl⟩⟩ ?_) ?_
    · rintro _ ⟨u, rfl⟩; rw [ciSup_unique]; exact finrank_paramAffineTangentSubspace_fin2_le ψ (u 0)
    · have hbd : BddAbove {r : ℕ | ∃ u : Fin 1 → Fin 2 → K,
          Module.finrank K ↥(⨆ j : Fin 1, paramAffineTangentSubspace ψ (u j)) = r} :=
        ⟨6, by
          rintro _ ⟨u, rfl⟩
          simpa using Submodule.finrank_le (⨆ j : Fin 1, paramAffineTangentSubspace ψ (u j))⟩
      refine le_trans ?_ (le_csSup hbd ⟨fun _ ↦ (0 : Fin 2 → K), rfl⟩)
      rw [ciSup_unique (s := fun _ : Fin 1 ↦ paramAffineTangentSubspace ψ 0)]
      let b : Fin 3 → Fin 6 → K := ![Pi.single 0 1, Pi.single 1 1, Pi.single 5 1]
      have hli : LinearIndependent K b := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
        have e0 := congrFun hg 0; have e1 := congrFun hg 1; have e5 := congrFun hg 5
        simp only [Fin.sum_univ_three, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          b, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_apply] at e0 e1 e5
        norm_num at e0 e1 e5; intro a; fin_cases a <;> assumption
      have hb_eq : ∀ a : Fin 3, b a ∈ paramAffineTangentSubspace ψ 0 := fun a ↦ by
        fin_cases a
        · exact (show (fun i ↦ eval 0 (ψ i)) = b 0 from by
            ext i; fin_cases i <;> simp [b, ψ]) ▸ eval_mem_paramAffineTangentSubspace ψ 0
        · exact range_jacobiMatrixAt_le_paramAffineTangentSubspace ψ 0 ⟨![1, 0], by
            ext i; fin_cases i <;>
              simp [b, ψ, Matrix.mulVec_eq_sum, TauCeti.jacobiMatrixAt_apply, pderiv_X]⟩
        · exact range_jacobiMatrixAt_le_paramAffineTangentSubspace ψ 0 ⟨![0, 1], by
            ext i; fin_cases i <;>
              simp [b, ψ, Matrix.mulVec_eq_sum, TauCeti.jacobiMatrixAt_apply, pderiv_X]⟩
      rw [show (3 : ℕ) = Module.finrank K ↥(Submodule.span K (Set.range b)) by
        rw [finrank_span_eq_card hli, Fintype.card_fin]]
      exact Submodule.finrank_mono (Submodule.span_le.mpr fun _ ⟨a, ha⟩ ↦ ha ▸ hb_eq a)
  have hpdim : projDim K S = 2 := by simp [projDim_def, hcone]
  have hnot_smooth : ¬ ∀ x ∈ projZariskiClosure S, IsSmoothPoint (projZariskiClosure S) x := by
    intro hsm
    have hv5 : (Pi.single 5 (1 : K) : Fin 6 → K) ≠ 0 := fun h ↦ by simpa using congrFun h 5
    have hvtx_mem : mk K (Pi.single 5 (1 : K)) hv5 ∈ projZariskiClosure S := by
      rw [mk_mem_projZariskiClosure_iff, mem_zariskiClosure_iff]; intro f hf
      let g : Fin 6 → Polynomial K := ![Polynomial.X, 0, 0, 0, 0, 1]
      have hg0 : MvPolynomial.aeval g f = 0 := Polynomial.eq_zero_of_infinite_isRoot _
        ((Set.finite_singleton (0 : K)).infinite_compl.mono fun x hx ↦ by
          have hx0 : x ≠ 0 := hx
          have hev := AlgHom.congr_fun (comp_aeval g (Polynomial.aeval x)) f
          simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval, aeval_eq_eval] at hev
          rw [show (fun i ↦ Polynomial.eval x (g i)) = ![x, 0, 0, 0, 0, 1] from by
            ext i; fin_cases i <;> simp [g]] at hev
          rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hev]
          have hm : (![x, 0, 0, 0, 0, 1] : Fin 6 → K) ∈ affineCone S := by
            rw [hcone_eq]
            exact ⟨(x, ![0, x⁻¹]), by ext i; fin_cases i <;> simp [ψ, mul_inv_cancel₀ hx0]⟩
          simpa [aeval_eq_eval] using mem_vanishingIdeal_iff.mp hf _ hm)
      have hev0 := congrArg (Polynomial.eval (0 : K)) hg0
      have h0 := AlgHom.congr_fun (comp_aeval g (Polynomial.aeval (0 : K))) f
      simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval, aeval_eq_eval] at h0
      rw [show (fun i ↦ Polynomial.eval 0 (g i)) = Pi.single 5 (1 : K) from by
        ext i; fin_cases i <;> simp [g]] at h0
      simpa [aeval_eq_eval, h0] using hev0
    have hsm_vtx := hsm _ hvtx_mem
    rw [isSmoothPoint_def, affineTangentSpace_projZariskiClosure,
      affineConeDim_projZariskiClosure, hcone,
      affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq S hv5 rfl] at hsm_vtx
    have htan_top : MvPolynomial.zariskiTangentSubspace
        (fun f : vanishingIdeal K (affineCone S) ↦ f.1) (Pi.single 5 (1 : K)) = ⊤ := by
      refine htop_of_mem _ fun u₀ u₁ ↦ ?_
      rw [MvPolynomial.mem_zariskiTangentSubspace_iff]; ext ⟨f, hf⟩
      let v : Fin 6 → K := ![1, u₀, u₀ ^ 2, u₀ ^ 3, u₀ ^ 4, u₁]
      have hsum := sum_pderiv_mul_eq_zero_of_infinite_line (a := Pi.single 5 (1 : K)) (v := v)
        ((Set.finite_singleton (0 : K)).infinite_compl.mono fun s hs ↦ by
          have hs0 : s ≠ 0 := hs
          rw [Set.mem_ofPred_eq, hcone_eq]; refine ⟨(s, ![u₀, (1 + u₁ * s) / s]), ?_⟩
          ext i; fin_cases i <;> simp [v, ψ, mul_div_cancel₀ _ hs0, mul_comm]) hf
      simpa [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, v] using hsum
    rw [htan_top, finrank_top, Module.finrank_fin_fun] at hsm_vtx; omega
  have hsec_le : affineConeDim K (secantVariety 2 S) ≤ 5 := by
    rw [terracini_affineConeDim_eq_sSup hparam 2]
    refine csSup_le ⟨_, ⟨fun _ _ ↦ 0, rfl⟩⟩ ?_; rintro _ ⟨u, rfl⟩
    let gens : Fin 5 → Fin 6 → K :=
      ![fun k ↦ eval (u 0) (ψ k), fun k ↦ eval (u 0) (pderiv 0 (ψ k)),
        fun k ↦ eval (u 1) (ψ k), fun k ↦ eval (u 1) (pderiv 0 (ψ k)), Pi.single 5 (1 : K)]
    have hp1 : ∀ (v : Fin 2 → K), (fun k ↦ eval v (pderiv 1 (ψ k))) = gens 4 := fun v ↦ by
      ext k; fin_cases k <;> simp [gens, ψ, pderiv_X]
    have hmem : ∀ a : Fin 5, gens a ∈ Submodule.span K (Set.range gens) :=
      fun a ↦ Submodule.subset_span ⟨a, rfl⟩
    have hjac : ∀ (v : Fin 2 → K) (a : Fin 5), (fun k ↦ eval v (pderiv 0 (ψ k))) = gens a →
        LinearMap.range (TauCeti.jacobiMatrixAt ψ v).mulVecLin ≤
          Submodule.span K (Set.range gens) := fun v a ha _ ⟨w, hw⟩ ↦ hw ▸ by
      rw [show (TauCeti.jacobiMatrixAt ψ v).mulVecLin w = w 0 • gens a + w 1 • gens 4 by
        ext k; simp [← ha, ← hp1 v, Matrix.mulVec_eq_sum, TauCeti.jacobiMatrixAt_apply]]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem a)) (Submodule.smul_mem _ _ (hmem 4))
    have hle : ⨆ j : Fin 2, paramAffineTangentSubspace ψ (u j) ≤
        Submodule.span K (Set.range gens) := iSup_le fun j ↦ by
      rw [paramAffineTangentSubspace_def, sup_le_iff, Submodule.span_le, Set.singleton_subset_iff]
      fin_cases j
      · exact ⟨hmem 0, hjac (u 0) 1 rfl⟩
      · exact ⟨hmem 2, hjac (u 1) 3 rfl⟩
    rw [← Fintype.range_linearCombination] at hle
    exact (Submodule.finrank_mono hle).trans ((LinearMap.finrank_range_le _).trans (by simp))
  have hlt5 : projDim K (secantVariety 2 S) < 5 := by rw [projDim_def]; omega
  refine ⟨hS_ne, hirr, hND, hpdim, hnot_smooth,
    ⟨by rw [isSecantDefective_def, hpdim, expectedSecantDim_def]; simp [hlt5], hlt5⟩, ?_⟩
  rintro ⟨e, he⟩
  have hsm := (veronese_satisfies_severi_hypotheses (K := K) e).2.2.2.2.1
  rw [← he, projZariskiClosure_idem] at hsm; exact hnot_smooth hsm

/-- **Severi's classification (1901)**: over an algebraically closed field $K$ of characteristic
zero, every nonempty irreducible nondegenerate projective surface $S \subseteq \mathbb{P}^5_K$
whose projective Zariski closure is smooth at every point and which is $2$-secant defective in
$\mathbb{P}^5$ has projective Zariski closure projectively equivalent to the quadratic Veronese
surface $\nu_2(\mathbb{P}^2)$.

Reference: F. Severi, *Intorno ai punti doppi impropri di una superficie generale dello spazio a
quattro dimensioni, e ai suoi punti tripli apparenti*, Rend. Circ. Mat. Palermo **15** (1901),
33–51; cf. E. Mezzetti and D. Portelli, *A tour through some classical theorems on algebraic
surfaces*, An. Ştiinţ. Univ. Ovidius Constanţa Ser. Mat. **5** (1997), no. 2, 51–78, Theorem 3. -/
theorem severi_secant_classification {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (S : Set (ℙ K (Fin 6 → K))) (hS : S.Nonempty)
    (hirr : (vanishingIdeal K (affineCone S)).IsPrime) (hND : IsNondegenerate S)
    (hdim : projDim K S = 2)
    (hsmooth : ∀ x ∈ projZariskiClosure S, IsSmoothPoint (projZariskiClosure S) x)
    (hdef : IsSecantDefectiveSurfaceInP5 K S) :
    ∃ e : (Fin (TauCeti.veroneseDim 3 2) → K) ≃ₗ[K] (Fin 6 → K), projZariskiClosure S =
      Projectivization.map e.toLinearMap e.injective '' Set.range (veronese (N := 3) K 2) :=
  PaperLib.AlgebraicGeometry.ProjectiveSpace.exists_linearEquiv_veronese_of_isClosedSeveriSurface
    (PaperLib.AlgebraicGeometry.ProjectiveSpace.isClosedSeveriSurface_projZariskiClosure
      hS hirr hND hdim hsmooth hdef.2)

/-- Every smooth nondegenerate irreducible surface $S \subset \mathbb{P}^5_K$ over an
algebraically closed field of characteristic zero that is not projectively equivalent to the
quadratic Veronese surface satisfies $\dim \mathrm{Sec}(S) = 5$. -/
theorem projDim_secantVariety_eq_five_of_not_veronese {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] {S : Set (ℙ K (Fin 6 → K))} (hS : S.Nonempty)
    (hirr : (vanishingIdeal K (affineCone S)).IsPrime) (hND : IsNondegenerate S)
    (hdim : projDim K S = 2)
    (hsmooth : ∀ x ∈ projZariskiClosure S, IsSmoothPoint (projZariskiClosure S) x)
    (hnotV : ¬ ∃ e : (Fin (TauCeti.veroneseDim 3 2) → K) ≃ₗ[K] (Fin 6 → K),
      projZariskiClosure S =
        Projectivization.map e.toLinearMap e.injective '' Set.range (veronese (N := 3) K 2)) :
    projDim K (secantVariety 2 S) = 5 := by
  have hle := projDim_secantVariety_surface_le_five hirr hS hdim
  by_contra hne; have hlt := lt_of_le_of_ne hle hne
  refine hnotV (severi_secant_classification S hS hirr hND hdim hsmooth ⟨?_, hlt⟩)
  rw [isSecantDefective_def, hdim]; simpa [expectedSecantDim_def] using hlt

end SurfaceSecantAndSeveri

/-! ### Part 4: General projections to $\mathbb{P}^3$, Franchetta, and Steiner Roman surface -/

section GeneralProjectionAndFranchetta

/-- **General Projection Theorem** (Zariski-open form): for every general surface
$S \subset \mathbb{P}^4_K$, there exists a proper locus $Z \subset \mathbb{P}^4_K$ ($\dim Z < 4$)
such that every surjective linear projection $G : K^5 \to K^4$ whose center is disjoint from $Z$
and whose domain contains $S$ maps $S$ to a surface with ordinary singularities. -/
def GeneralProjectionHasOrdinarySingularities (K : Type*) [Field K]
    (IsGeneralP4Surface : Set (ℙ K (Fin 5 → K)) → Prop)
    (HasOrdinaryP3Singularities : Set (ℙ K (Fin 4 → K)) → Prop) : Prop :=
  ∀ S : Set (ℙ K (Fin 5 → K)), IsGeneralP4Surface S →
    ∃ Z : Set (ℙ K (Fin 5 → K)), projDim K Z < 4 ∧
      ∀ G : (Fin 5 → K) →ₗ[K] (Fin 4 → K), Function.Surjective G →
        Disjoint Z ((LinearMap.ker G).projectivization : Set (ℙ K (Fin 5 → K))) →
        S ⊆ linearProjectionDomain G → HasOrdinaryP3Singularities (linearProjection G '' S)

theorem generalProjectionHasOrdinarySingularities_def (K : Type*) [Field K]
    (IsGeneralP4Surface : Set (ℙ K (Fin 5 → K)) → Prop)
    (HasOrdinaryP3Singularities : Set (ℙ K (Fin 4 → K)) → Prop) :
    GeneralProjectionHasOrdinarySingularities K IsGeneralP4Surface HasOrdinaryP3Singularities ↔
      ∀ S : Set (ℙ K (Fin 5 → K)), IsGeneralP4Surface S →
        ∃ Z : Set (ℙ K (Fin 5 → K)), projDim K Z < 4 ∧
          ∀ G : (Fin 5 → K) →ₗ[K] (Fin 4 → K), Function.Surjective G →
            Disjoint Z ((LinearMap.ker G).projectivization : Set (ℙ K (Fin 5 → K))) →
            S ⊆ linearProjectionDomain G →
            HasOrdinaryP3Singularities (linearProjection G '' S) := Iff.rfl

/-- Over an infinite field, `GeneralProjectionHasOrdinarySingularities` applied to any proper
general surface $S \subset \mathbb{P}^4_K$ ($\dim S < 4$) yields a projection with ordinary
singularities. -/
theorem exists_general_projection_ordinary_of_projDim_lt {K : Type*} [Field K] [Infinite K]
    {IsGeneralP4Surface : Set (ℙ K (Fin 5 → K)) → Prop}
    {HasOrdinaryP3Singularities : Set (ℙ K (Fin 4 → K)) → Prop}
    (hGP : GeneralProjectionHasOrdinarySingularities K IsGeneralP4Surface
      HasOrdinaryP3Singularities)
    {S : Set (ℙ K (Fin 5 → K))} (hS : IsGeneralP4Surface S) (hdim : projDim K S < 4) :
    ∃ G : (Fin 5 → K) →ₗ[K] (Fin 4 → K), Function.Surjective G ∧ S ⊆ linearProjectionDomain G ∧
      HasOrdinaryP3Singularities (linearProjection G '' S) := by
  obtain ⟨Z, hZ, hG_all⟩ := hGP S hS
  obtain ⟨G, hsurj, hdisj, hdom⟩ := exists_surjective_linearProjection_of_projDim_lt hZ hdim
  exact ⟨G, hsurj, hdom, hG_all G hsurj hdisj hdom⟩

/-- **Franchetta's Theorem** (Zariski-open form): for every general non-Veronese surface
$S \subset \mathbb{P}^4_K$, there exists a proper locus $Z \subset \mathbb{P}^4_K$ ($\dim Z < 4$)
such that every surjective linear projection $G : K^5 \to K^4$ whose center is disjoint from $Z$
and whose domain contains $S$ maps $S$ to a surface whose nonempty double curve has prime
affine-cone vanishing ideal. -/
def FranchettaDoubleCurveIrreducible (K : Type*) [Field K]
    (IsGeneralP4Surface : Set (ℙ K (Fin 5 → K)) → Prop)
    (IsVeroneseProjectionInP4 : Set (ℙ K (Fin 5 → K)) → Prop)
    (doubleCurve : Set (ℙ K (Fin 4 → K)) → Set (ℙ K (Fin 4 → K))) : Prop :=
  ∀ S : Set (ℙ K (Fin 5 → K)), IsGeneralP4Surface S → ¬ IsVeroneseProjectionInP4 S →
    ∃ Z : Set (ℙ K (Fin 5 → K)), projDim K Z < 4 ∧
      ∀ G : (Fin 5 → K) →ₗ[K] (Fin 4 → K), Function.Surjective G →
        Disjoint Z ((LinearMap.ker G).projectivization : Set (ℙ K (Fin 5 → K))) →
        S ⊆ linearProjectionDomain G → (doubleCurve (linearProjection G '' S)).Nonempty →
        (vanishingIdeal K (affineCone (doubleCurve (linearProjection G '' S)))).IsPrime

theorem franchettaDoubleCurveIrreducible_def (K : Type*) [Field K]
    (IsGeneralP4Surface : Set (ℙ K (Fin 5 → K)) → Prop)
    (IsVeroneseProjectionInP4 : Set (ℙ K (Fin 5 → K)) → Prop)
    (doubleCurve : Set (ℙ K (Fin 4 → K)) → Set (ℙ K (Fin 4 → K))) :
    FranchettaDoubleCurveIrreducible K IsGeneralP4Surface IsVeroneseProjectionInP4 doubleCurve ↔
      ∀ S : Set (ℙ K (Fin 5 → K)), IsGeneralP4Surface S → ¬ IsVeroneseProjectionInP4 S →
        ∃ Z : Set (ℙ K (Fin 5 → K)), projDim K Z < 4 ∧
          ∀ G : (Fin 5 → K) →ₗ[K] (Fin 4 → K), Function.Surjective G →
            Disjoint Z ((LinearMap.ker G).projectivization : Set (ℙ K (Fin 5 → K))) →
            S ⊆ linearProjectionDomain G → (doubleCurve (linearProjection G '' S)).Nonempty →
            (vanishingIdeal K (affineCone (doubleCurve (linearProjection G '' S)))).IsPrime :=
  Iff.rfl

/-- Affine equation $x^2 y^2 + y^2 z^2 + z^2 x^2 - x y z = 0$ of the **Steiner Roman surface**. -/
noncomputable def steinerRomanPoly (R : Type*) [CommRing R] : MvPolynomial (Fin 3) R :=
  X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 2 * X 2 ^ 2 + X 2 ^ 2 * X 0 ^ 2 - X 0 * X 1 * X 2

theorem steinerRomanPoly_def (R : Type*) [CommRing R] : steinerRomanPoly R =
    X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 2 * X 2 ^ 2 + X 2 ^ 2 * X 0 ^ 2 - X 0 * X 1 * X 2 := by rfl

@[simp, grind =] theorem eval_steinerRomanPoly {R : Type*} [CommRing R] (p : Fin 3 → R) :
    eval p (steinerRomanPoly R) = p 0 ^ 2 * p 1 ^ 2 + p 1 ^ 2 * p 2 ^ 2 + p 2 ^ 2 * p 0 ^ 2 -
      p 0 * p 1 * p 2 := by simp [steinerRomanPoly_def]

@[simp, grind =] theorem pderiv_steinerRomanPoly_zero {R : Type*} [CommRing R] :
    pderiv 0 (steinerRomanPoly R) = 2 * X 0 * X 1 ^ 2 + 2 * X 2 ^ 2 * X 0 - X 1 * X 2 := by
  simp [steinerRomanPoly_def, pderiv_X]; ring

@[simp, grind =] theorem pderiv_steinerRomanPoly_one {R : Type*} [CommRing R] :
    pderiv 1 (steinerRomanPoly R) = 2 * X 0 ^ 2 * X 1 + 2 * X 1 * X 2 ^ 2 - X 0 * X 2 := by
  simp [steinerRomanPoly_def, pderiv_X]; ring

@[simp, grind =] theorem pderiv_steinerRomanPoly_two {R : Type*} [CommRing R] :
    pderiv 2 (steinerRomanPoly R) = 2 * X 1 ^ 2 * X 2 + 2 * X 2 * X 0 ^ 2 - X 0 * X 1 := by
  simp [steinerRomanPoly_def, pderiv_X]; ring

/-- **Steiner Roman surface sharpness witness**: over $\mathbb{Q}$, the singular locus of
`steinerRomanPoly ℚ` contains all three coordinate axes and its vanishing ideal is not prime. -/
theorem steinerRoman_doubleCurve_reducible_rat :
    let S : Set (Fin 3 → ℚ) :=
      {p | ∀ P ∈ singularJacobianIdeal (steinerRomanPoly ℚ), eval p P = 0}
    (∀ t : ℚ, ![t, 0, 0] ∈ S ∧ ![0, t, 0] ∈ S ∧ ![0, 0, t] ∈ S) ∧
      ¬ (vanishingIdeal ℚ S).IsPrime := by
  intro S
  have haxes : ∀ t : ℚ, ![t, 0, 0] ∈ S ∧ ![0, t, 0] ∈ S ∧ ![0, 0, t] ∈ S := fun t ↦
    have hm : ∀ p : Fin 3 → ℚ, eval p (steinerRomanPoly ℚ) = 0 →
        (∀ i, eval p (pderiv i (steinerRomanPoly ℚ)) = 0) → p ∈ S := fun _ hF hd ↦
      (forall_mem_singularJacobianIdeal_eval_eq_zero_iff _ _).mpr ⟨hF, hd⟩
    ⟨hm _ (by simp) fun i ↦ by fin_cases i <;> simp, hm _ (by simp) fun i ↦ by fin_cases i <;> simp,
     hm _ (by simp) fun i ↦ by fin_cases i <;> simp⟩
  refine ⟨haxes, fun hprime ↦ ?_⟩
  have hprod_mem : (X 0 * X 1 : MvPolynomial (Fin 3) ℚ) ∈ vanishingIdeal ℚ S := by
    rw [mem_vanishingIdeal_iff]; intro p hp
    rw [Set.mem_ofPred_eq, forall_mem_singularJacobianIdeal_eval_eq_zero_iff] at hp
    have hF := hp.1; have h0 := hp.2 0; have h1 := hp.2 1; have h2 := hp.2 2
    simp only [eval_steinerRomanPoly, pderiv_steinerRomanPoly_zero, pderiv_steinerRomanPoly_one,
      pderiv_steinerRomanPoly_two, map_sub, map_add, map_mul, map_pow, map_ofNat, eval_X]
      at hF h0 h1 h2
    have hxyz : p 0 * p 1 * p 2 = 0 := by
      have hid : p 0 * (2 * p 0 * p 1 ^ 2 + 2 * p 2 ^ 2 * p 0 - p 1 * p 2) +
          p 1 * (2 * p 0 ^ 2 * p 1 + 2 * p 1 * p 2 ^ 2 - p 0 * p 2) +
          p 2 * (2 * p 1 ^ 2 * p 2 + 2 * p 2 * p 0 ^ 2 - p 0 * p 1) -
          4 * (p 0 ^ 2 * p 1 ^ 2 + p 1 ^ 2 * p 2 ^ 2 + p 2 ^ 2 * p 0 ^ 2 - p 0 * p 1 * p 2) =
          p 0 * p 1 * p 2 := by ring
      rw [h0, h1, h2, hF] at hid; linarith
    have : 0 ≤ p 1 ^ 2 * p 2 ^ 2 := by positivity
    have : 0 ≤ p 2 ^ 2 * p 0 ^ 2 := by positivity
    simpa [aeval_eq_eval] using sq_eq_zero_iff.mp (by nlinarith : (p 0 * p 1) ^ 2 = 0)
  rcases hprime.mem_or_mem hprod_mem with hX0 | hX1
  · exact absurd (mem_vanishingIdeal_iff.mp hX0 ![1, 0, 0] (haxes 1).1) (by simp)
  · exact absurd (mem_vanishingIdeal_iff.mp hX1 ![0, 1, 0] (haxes 1).2.1) (by simp)

end GeneralProjectionAndFranchetta

end Projectivization
