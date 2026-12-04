module

public import PaperLib.Combinatorics.Polytope.CubeCover.AffineHyperplane
public import Mathlib.Data.Fintype.Pi

import Mathlib.Combinatorics.Nullstellensatz

/-!
# Alon–Füredi Hyperplane Covering Theorem for Cartesian Grids

Generalization of the Boolean hypercube non-covering theorem to arbitrary finite Cartesian grids
$\prod_{i \in \iota} S_i \subseteq K^\iota$ over an arbitrary field $K$ (Alon and Füredi, 1993):

1. **Affine-equivalence invariance of hyperplanes**: `PaperLib.AffineSubspace.IsHyperplane` is
   preserved and reflected under preimage (`isHyperplane_comap_affineEquiv_iff`) and image
   (`isHyperplane_map_affineEquiv_iff`) along any affine equivalence over a division ring.
2. **Alon–Füredi theorem over arbitrary fields**: if $S_i \subseteq K$ are finite subsets with a
   distinguished grid point $p \in \prod_{i \in \iota} S_i$, and $\mathcal{H}$ is a multiset (or
   finite set) of affine hyperplanes in $K^\iota$ covering $\bigl(\prod_{i \in \iota} S_i\bigr)
   \setminus \{p\}$ while every $H \in \mathcal{H}$ misses $p$, then
   $\sum_{i \in \iota} (|S_i| - 1) \le |\mathcal{H}|$
   (`card_le_of_hyperplane_cover_sdiff_singleton`,
   `card_le_of_hyperplane_finset_cover_sdiff_singleton`), proved via Alon's Combinatorial
   Nullstellensatz.
3. **Coordinate-hyperplane sharpness**: the $\sum_{i \in \iota} (|S_i| - 1)$ coordinate
   hyperplanes $\{x \in K^\iota : x_i = s\}$ for $i \in \iota$ and $s \in S_i \setminus \{p_i\}$
   form a set of distinct affine hyperplanes covering $\bigl(\prod_{i \in \iota} S_i\bigr)
   \setminus \{p\}$ and missing $p$ (`exists_hyperplane_cover_sdiff_singleton_card_eq`).
4. **Euclidean specialization and concrete grid witness**: transfer to
   `EuclideanSpace ℝ (Fin d)` via `(WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toAffineEquiv`
   (`card_le_of_hyperplane_cover_sdiff_singleton_euclidean`,
   `exists_hyperplane_cover_sdiff_singleton_card_eq_euclidean`), together with a non-Boolean
   $3 \times 3$ rational grid witness (`exists_hyperplane_cover_grid_fin_two_rat`).

## Main declarations

- `PaperLib.AffineSubspace.isHyperplane_comap_affineEquiv_iff`,
  `PaperLib.AffineSubspace.isHyperplane_map_affineEquiv_iff`.
- `PaperLib.AffineSubspace.card_le_of_hyperplane_cover_sdiff_singleton`,
  `PaperLib.AffineSubspace.card_le_of_hyperplane_finset_cover_sdiff_singleton`.
- `PaperLib.AffineSubspace.exists_hyperplane_cover_sdiff_singleton_card_eq`.
- `PaperLib.AffineSubspace.card_le_of_hyperplane_cover_sdiff_singleton_euclidean`,
  `PaperLib.AffineSubspace.exists_hyperplane_cover_sdiff_singleton_card_eq_euclidean`.
- `PaperLib.AffineSubspace.exists_hyperplane_cover_grid_fin_two_rat`.
-/

public section

namespace PaperLib.AffineSubspace

/-! ### 1. Affine-Equivalence Invariance of Hyperplanes -/

section AffineEquivTransfer

variable {K V₁ P₁ V₂ P₂ : Type*} [DivisionRing K]
  [AddCommGroup V₁] [Module K V₁] [AddTorsor V₁ P₁]
  [AddCommGroup V₂] [Module K V₂] [AddTorsor V₂ P₂]

private lemma isCoatom_comap_linearEquiv_iff (e : V₁ ≃ₗ[K] V₂) (W : Submodule K V₂) :
    IsCoatom (W.comap e.toLinearMap) ↔ IsCoatom W := by
  have hmap_comap : ∀ U : Submodule K V₂, (U.comap e.toLinearMap).map e.toLinearMap = U :=
    fun U ↦ Submodule.map_comap_eq_of_surjective e.surjective U
  have hcomap_map : ∀ U : Submodule K V₁, (U.map e.toLinearMap).comap e.toLinearMap = U :=
    fun U ↦ Submodule.comap_map_eq_of_injective e.injective U
  refine ⟨fun hco ↦ ⟨fun htop ↦ hco.1 (by simp [htop]), fun U hWU ↦ ?_⟩,
    fun hco ↦ ⟨fun htop ↦ hco.1 ?_, fun U hWU ↦ ?_⟩⟩
  · have hlt : W.comap e.toLinearMap < U.comap e.toLinearMap :=
      lt_of_le_of_ne (Submodule.comap_mono hWU.le) fun heq ↦
        hWU.ne (by rw [← hmap_comap W, heq, hmap_comap U])
    have htop := hco.2 _ hlt
    rw [← hmap_comap U, htop, eq_top_iff]
    exact fun y _ ↦ ⟨e.symm y, Submodule.mem_top, e.apply_symm_apply y⟩
  · rw [← hmap_comap W, htop, eq_top_iff]
    exact fun y _ ↦ ⟨e.symm y, Submodule.mem_top, e.apply_symm_apply y⟩
  · have hlt : W < U.map e.toLinearMap :=
      lt_of_le_of_ne
        (by rw [← hmap_comap W]; exact Submodule.map_mono hWU.le)
        fun heq ↦ hWU.ne (by rw [← hcomap_map U, ← heq])
    rw [← hcomap_map U, hco.2 _ hlt, Submodule.comap_top]

/-- Preimage under an affine equivalence preserves and reflects
`PaperLib.AffineSubspace.IsHyperplane`. -/
theorem isHyperplane_comap_affineEquiv_iff (e : P₁ ≃ᵃ[K] P₂) (H : AffineSubspace K P₂) :
    IsHyperplane (H.comap (e : P₁ →ᵃ[K] P₂)) ↔ IsHyperplane H := by
  rw [isHyperplane_iff, isHyperplane_iff]
  have hne_iff : (H.comap (e : P₁ →ᵃ[K] P₂) : Set P₁).Nonempty ↔ (H : Set P₂).Nonempty :=
    ⟨fun ⟨x, hx⟩ ↦ ⟨e x, hx⟩, fun ⟨y, hy⟩ ↦ ⟨e.symm y, by simp [hy]⟩⟩
  refine ⟨fun ⟨hne, hco⟩ ↦ ⟨hne_iff.mp hne, ?_⟩, fun ⟨hne, hco⟩ ↦ ⟨hne_iff.mpr hne, ?_⟩⟩
  · have hbot : H.comap (e : P₁ →ᵃ[K] P₂) ≠ ⊥ :=
      (_root_.AffineSubspace.nonempty_iff_ne_bot _).mp hne
    rw [_root_.AffineSubspace.direction_comap hbot, AffineEquiv.coe_linear] at hco
    exact (isCoatom_comap_linearEquiv_iff e.linear H.direction).mp hco
  · have hbot : H.comap (e : P₁ →ᵃ[K] P₂) ≠ ⊥ :=
      (_root_.AffineSubspace.nonempty_iff_ne_bot _).mp (hne_iff.mpr hne)
    rw [_root_.AffineSubspace.direction_comap hbot, AffineEquiv.coe_linear]
    exact (isCoatom_comap_linearEquiv_iff e.linear H.direction).mpr hco

/-- Image under an affine equivalence preserves and reflects
`PaperLib.AffineSubspace.IsHyperplane`. -/
theorem isHyperplane_map_affineEquiv_iff (e : P₁ ≃ᵃ[K] P₂) (H : AffineSubspace K P₁) :
    IsHyperplane (H.map (e : P₁ →ᵃ[K] P₂)) ↔ IsHyperplane H := by
  rw [← _root_.AffineSubspace.comap_symm]
  exact isHyperplane_comap_affineEquiv_iff e.symm H

end AffineEquivTransfer

/-! ### 2. Linear-Functional Representation and Polynomial Encoding over Fields -/

section FieldHelpers

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private def linearFormSubspace (φ : V →ₗ[K] K) (c : K) : AffineSubspace K V where
  carrier := {x : V | φ x = c}
  smul_vsub_vadd_mem' t p₁ p₂ p₃ h₁ h₂ h₃ := by
    change φ (t • (p₁ - p₂) + p₃) = c
    rw [map_add, map_smul, map_sub, smul_eq_mul, h₁, h₂, h₃]
    ring

private lemma mem_linearFormSubspace_iff {φ : V →ₗ[K] K} {c : K} {x : V} :
    x ∈ linearFormSubspace φ c ↔ φ x = c := Iff.rfl

private lemma isHyperplane_linearFormSubspace {φ : V →ₗ[K] K} (hφ : φ ≠ 0) (c : K) :
    IsHyperplane (linearFormSubspace φ c) := by
  have hex : ∃ v₀ : V, φ v₀ ≠ 0 := by
    by_contra! hall
    exact hφ (LinearMap.ext hall)
  obtain ⟨v₀, hv₀⟩ := hex
  let p₀ : V := (c * (φ v₀)⁻¹) • v₀
  have hp₀ : p₀ ∈ linearFormSubspace φ c := by
    change φ ((c * (φ v₀)⁻¹) • v₀) = c
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv₀, mul_one]
  have hdir : (linearFormSubspace φ c).direction = LinearMap.ker φ := by
    ext v
    rw [← _root_.AffineSubspace.vadd_mem_iff_mem_direction _ hp₀, vadd_eq_add,
      mem_linearFormSubspace_iff, LinearMap.mem_ker, map_add]
    have hp₀_eq : φ p₀ = c := hp₀
    rw [hp₀_eq]
    exact ⟨fun h ↦ add_right_cancel (h.trans (zero_add c).symm), fun h ↦ by rw [h, zero_add]⟩
  rw [isHyperplane_iff, hdir]
  refine ⟨⟨p₀, hp₀⟩, fun htop ↦ hv₀ (LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)),
    fun U hU ↦ ?_⟩
  obtain ⟨u, huU, hu_ker⟩ := IsConcreteLE.exists_of_lt hU
  have hφu : φ u ≠ 0 := hu_ker
  rw [eq_top_iff]
  intro x _
  have hx_ker : x - (φ x * (φ u)⁻¹) • u ∈ LinearMap.ker φ := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc,
      inv_mul_cancel₀ hφu, mul_one, sub_self]
  have hx_mem : (x - (φ x * (φ u)⁻¹) • u) + (φ x * (φ u)⁻¹) • u ∈ U :=
    U.add_mem (hU.le hx_ker) (U.smul_mem _ huU)
  simpa [sub_add_cancel] using hx_mem

private lemma exists_linearForm_eq_of_isHyperplane {H : AffineSubspace K V}
    (hH : IsHyperplane H) :
    ∃ (φ : V →ₗ[K] K) (c : K), φ ≠ 0 ∧ ∀ x : V, x ∈ H ↔ φ x = c := by
  obtain ⟨⟨p₀, hp₀⟩, hco⟩ := isHyperplane_iff H |>.mp hH
  obtain ⟨v₀, _, hv₀W⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hco.1)
  have hsup_lt : H.direction < H.direction ⊔ Submodule.span K ({v₀} : Set V) :=
    lt_of_le_of_ne le_sup_left fun heq ↦
      hv₀W (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v₀))
  have hsup_top : H.direction ⊔ Submodule.span K ({v₀} : Set V) = ⊤ := hco.2 _ hsup_lt
  let f : K →ₗ[K] V ⧸ H.direction :=
    H.direction.mkQ.comp (LinearMap.toSpanSingleton K V v₀)
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro c hc
    have hmem : c • v₀ ∈ H.direction :=
      (Submodule.Quotient.mk_eq_zero H.direction).mp hc
    by_cases hc0 : c = 0
    · simp [hc0]
    · exfalso
      have hv_in : c⁻¹ • (c • v₀) ∈ H.direction := H.direction.smul_mem c⁻¹ hmem
      rw [inv_smul_smul₀ hc0] at hv_in
      exact hv₀W hv_in
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective H.direction y
    have hx_top : x ∈ H.direction ⊔ Submodule.span K ({v₀} : Set V) := by
      rw [hsup_top]; trivial
    rcases Submodule.mem_sup.mp hx_top with ⟨w, hw, z, hz, rfl⟩
    rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    change H.direction.mkQ (c • v₀) = H.direction.mkQ (w + c • v₀)
    have hw0 : H.direction.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero H.direction).mpr hw
    rw [map_add, hw0, zero_add]
  let e : K ≃ₗ[K] V ⧸ H.direction := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
  let φ : V →ₗ[K] K := e.symm.toLinearMap.comp H.direction.mkQ
  have hφ_v₀ : φ v₀ = 1 := by
    have hf1 : e 1 = H.direction.mkQ v₀ := by
      change H.direction.mkQ ((1 : K) • v₀) = H.direction.mkQ v₀
      rw [one_smul]
    change e.symm (H.direction.mkQ v₀) = 1
    rw [← hf1, e.symm_apply_apply]
  have hφ_ne : φ ≠ 0 := fun h0 ↦ one_ne_zero (hφ_v₀.symm.trans (by simp [h0]))
  refine ⟨φ, φ p₀, hφ_ne, fun x ↦ ?_⟩
  have hp₀' : p₀ ∈ H := hp₀
  rw [← _root_.AffineSubspace.vsub_right_mem_direction_iff_mem hp₀', vsub_eq_sub,
    ← Submodule.Quotient.mk_eq_zero H.direction]
  change H.direction.mkQ (x - p₀) = 0 ↔ φ x = φ p₀
  have hker : H.direction.mkQ (x - p₀) = 0 ↔ e.symm (H.direction.mkQ (x - p₀)) = 0 :=
    ⟨fun h ↦ by rw [h, map_zero], fun h ↦ e.symm.injective (by simpa using h)⟩
  rw [hker]
  change φ (x - p₀) = 0 ↔ φ x = φ p₀
  rw [map_sub, sub_eq_zero]

end FieldHelpers

section PolynomialHelpers

open MvPolynomial MonomialOrder

private lemma totalDegree_finset_sum_le {K ι α : Type*} [Field K] (s : Finset α)
    (f : α → MvPolynomial ι K) (n : ℕ) (hf : ∀ a ∈ s, (f a).totalDegree ≤ n) :
    (∑ a ∈ s, f a).totalDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self a t))
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)))

private lemma totalDegree_finset_prod_le_card {K ι α : Type*} [Field K] (s : Finset α)
    (f : α → MvPolynomial ι K) (hf : ∀ a ∈ s, (f a).totalDegree ≤ 1) :
    (∏ a ∈ s, f a).totalDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat]
    have ha : (f a).totalDegree ≤ 1 := hf a (Finset.mem_insert_self a t)
    have ht : (∏ b ∈ t, f b).totalDegree ≤ t.card :=
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    exact (totalDegree_mul _ _).trans (by omega)

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def linearFormPoly (φ : (ι → K) →ₗ[K] K) (c : K) : MvPolynomial ι K :=
  (∑ i : ι, C (φ (Pi.single i 1)) * X i) - C c

private lemma eval_linearFormPoly (φ : (ι → K) →ₗ[K] K) (c : K) (x : ι → K) :
    eval x (linearFormPoly φ c) = φ x - c := by
  simp only [linearFormPoly, map_sub, map_sum, map_mul, eval_C, eval_X]
  have hx : x = ∑ i : ι, x i • Pi.single i (1 : K) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private lemma totalDegree_linearFormPoly_le_one (φ : (ι → K) →ₗ[K] K) (c : K) :
    (linearFormPoly φ c).totalDegree ≤ 1 := by
  dsimp only [linearFormPoly]
  refine (totalDegree_sub_C_le _ c).trans ?_
  refine totalDegree_finset_sum_le Finset.univ _ 1 fun i _ ↦ ?_
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X, zero_add])

end PolynomialHelpers

/-! ### 3. Alon–Füredi Hyperplane Covering Theorem and Coordinate Sharpness -/

section AlonFuredi

open MvPolynomial MonomialOrder

/-- **Alon–Füredi Hyperplane Covering Theorem**: let $S_i \subseteq K$ be finite subsets over a
field $K$, let $p \in \prod_{i \in \iota} S_i$, and let $\mathcal{H}$ be a multiset of affine
hyperplanes in $K^\iota$. If every grid point $x \in \prod_{i \in \iota} S_i$ with $x \neq p$ lies
in some $H \in \mathcal{H}$ while no $H \in \mathcal{H}$ contains $p$, then
$\sum_{i \in \iota} (|S_i| - 1) \le |\mathcal{H}|$. -/
theorem card_le_of_hyperplane_cover_sdiff_singleton
    {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset K) (p : ι → K) (hp : ∀ i, p i ∈ S i)
    (ℋ : Multiset (AffineSubspace K (ι → K)))
    (hH : ∀ H ∈ ℋ, IsHyperplane H)
    (hcov : ∀ x ∈ Fintype.piFinset S, x ≠ p → ∃ H ∈ ℋ, x ∈ H)
    (hmiss : ∀ H ∈ ℋ, p ∉ H) :
    ∑ i : ι, ((S i).card - 1) ≤ ℋ.card := by
  classical
  by_contra! hlt
  let ℋ₀ : Finset (AffineSubspace K (ι → K)) := ℋ.toFinset
  have hcard₀ : ℋ₀.card ≤ ℋ.card := Multiset.toFinset_card_le ℋ
  have hex : ∀ H : ℋ₀, ∃ (φ : (ι → K) →ₗ[K] K) (c : K),
      φ ≠ 0 ∧ ∀ x : ι → K, x ∈ H.1 ↔ φ x = c :=
    fun H ↦ exists_linearForm_eq_of_isHyperplane (hH H.1 (Multiset.mem_toFinset.mp H.2))
  choose φMap cVal _ hmem_iff using hex
  let L : ℋ₀ → MvPolynomial ι K := fun H ↦ linearFormPoly (φMap H) (cVal H)
  let Rpoly : MvPolynomial ι K := ∏ H : ℋ₀, L H
  have hR_deg : Rpoly.totalDegree ≤ ℋ₀.card := by
    simpa [Rpoly] using totalDegree_finset_prod_le_card Finset.univ L
      fun H _ ↦ totalDegree_linearFormPoly_le_one (φMap H) (cVal H)
  have hR_eval_p : eval p Rpoly ≠ 0 := by
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro H _
    rw [eval_linearFormPoly, sub_ne_zero]
    exact fun hpH ↦ hmiss H.1 (Multiset.mem_toFinset.mp H.2) ((hmem_iff H p).mpr hpH)
  have hR_eval_cov : ∀ x ∈ Fintype.piFinset S, x ≠ p → eval x Rpoly = 0 := by
    intro x hx hxp
    obtain ⟨H, hH_mem, hxH⟩ := hcov x hx hxp
    let H' : ℋ₀ := ⟨H, Multiset.mem_toFinset.mpr hH_mem⟩
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ H') ?_
    rw [eval_linearFormPoly, sub_eq_zero]
    exact (hmem_iff H' x).mp hxH
  let Q : MvPolynomial ι K := ∏ i : ι, ∏ s ∈ (S i).erase (p i), (X i - C s)
  have hQ_eval_p : eval p Q ≠ 0 := by
    simp only [Q, map_prod, map_sub, eval_X, eval_C]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro s hs
    exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hs).symm
  have hQ_eval_cov : ∀ x ∈ Fintype.piFinset S, x ≠ p → eval x Q = 0 := by
    intro x hx hxp
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxp
    have hxi₀ : x i₀ ∈ (S i₀).erase (p i₀) :=
      Finset.mem_erase.mpr ⟨hi₀, Fintype.mem_piFinset.mp hx i₀⟩
    simp only [Q, map_prod, map_sub, eval_X, eval_C]
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    exact Finset.prod_eq_zero hxi₀ (sub_self (x i₀))
  let m : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ (S i).card - 1)
  have hm_apply : ∀ i : ι, m i = (S i).card - 1 := fun i ↦ rfl
  have hm_deg : m.degree = ∑ i : ι, ((S i).card - 1) := by
    rw [Finsupp.degree_eq_sum]
    rfl
  let _ : LinearOrder ι := WellOrderingRel.isWellOrder.linearOrder
  have hQi_monic : ∀ i : ι,
      degLex.Monic (∏ s ∈ (S i).erase (p i), (X i - C s : MvPolynomial ι K)) :=
    fun i ↦ Monic.prod fun s _ ↦ degLex.monic_X_sub_C i s
  have hQi_deg : ∀ i : ι,
      degLex.degree (∏ s ∈ (S i).erase (p i), (X i - C s : MvPolynomial ι K)) =
        Finsupp.single i ((S i).card - 1) := by
    intro i
    rw [degLex.degree_prod_of_regular]
    · simp only [degLex.degree_X_sub_C, Finset.sum_const, Finset.card_erase_of_mem (hp i)]
      ext j
      simp [Finsupp.single_apply]
    · intro s _
      rw [(degLex.monic_X_sub_C i s).leadingCoeff_eq_one]
      exact isRegular_one
  have hQ_monic : degLex.Monic Q := Monic.prod fun i _ ↦ hQi_monic i
  have hQ_degLex : degLex.degree Q = m := by
    dsimp only [Q]
    rw [degLex.degree_prod_of_regular]
    · ext j
      simp only [hQi_deg, hm_apply]
      change Finsupp.lapply (R := ℕ) j (∑ i : ι, Finsupp.single i ((S i).card - 1)) =
        (S j).card - 1
      rw [map_sum]
      simp only [Finsupp.lapply_apply, Finsupp.single_apply, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    · intro i _
      rw [(hQi_monic i).leadingCoeff_eq_one]
      exact isRegular_one
  have hQ_coeff : Q.coeff m = 1 := by
    rw [← hQ_degLex]
    exact hQ_monic.leadingCoeff_eq_one
  have hQ_totalDeg : Q.totalDegree = m.degree := by
    rw [← degree_degLexDegree, hQ_degLex]
  have hR_coeff : Rpoly.coeff m = 0 := by
    apply coeff_eq_zero_of_totalDegree_lt
    rw [← Finsupp.degree_apply, hm_deg]
    exact lt_of_le_of_lt hR_deg (lt_of_le_of_lt hcard₀ hlt)
  let α : K := eval p Rpoly / eval p Q
  have hα : α ≠ 0 := div_ne_zero hR_eval_p hQ_eval_p
  let P : MvPolynomial ι K := Rpoly - C α * Q
  have hP_coeff : P.coeff m ≠ 0 := by
    simp only [P, coeff_sub, coeff_C_mul, hR_coeff, hQ_coeff, mul_one, zero_sub, neg_ne_zero]
    exact hα
  have hP_deg_le : P.totalDegree ≤ m.degree := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [hm_deg]
      exact hR_deg.trans (hcard₀.trans hlt.le)
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add, hQ_totalDeg])
  have hP_deg_ge : m.degree ≤ P.totalDegree := by
    rw [Finsupp.degree_apply]
    exact le_totalDegree (mem_support_iff.mpr hP_coeff)
  have hP_deg : P.totalDegree = m.degree := le_antisymm hP_deg_le hP_deg_ge
  have hm_lt : ∀ i : ι, m i < (S i).card := by
    intro i
    rw [hm_apply]
    have hpos : 0 < (S i).card := Finset.card_pos.mpr ⟨p i, hp i⟩
    omega
  obtain ⟨x, hxS, hxP⟩ :=
    combinatorial_nullstellensatz_exists_eval_ne_zero P m hP_coeff hP_deg S hm_lt
  apply hxP
  have hx_pi : x ∈ Fintype.piFinset S := Fintype.mem_piFinset.mpr hxS
  by_cases hxp : x = p
  · subst hxp
    simp only [P, map_sub, map_mul, eval_C]
    dsimp only [α]
    rw [div_mul_cancel₀ _ hQ_eval_p, sub_self]
  · simp only [P, map_sub, map_mul, eval_C, hR_eval_cov x hx_pi hxp,
      hQ_eval_cov x hx_pi hxp, mul_zero, sub_zero]

/-- `Finset` version of `PaperLib.AffineSubspace.card_le_of_hyperplane_cover_sdiff_singleton`. -/
theorem card_le_of_hyperplane_finset_cover_sdiff_singleton
    {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset K) (p : ι → K) (hp : ∀ i, p i ∈ S i)
    (ℋ : Finset (AffineSubspace K (ι → K)))
    (hH : ∀ H ∈ ℋ, IsHyperplane H)
    (hcov : ∀ x ∈ Fintype.piFinset S, x ≠ p → ∃ H ∈ ℋ, x ∈ H)
    (hmiss : ∀ H ∈ ℋ, p ∉ H) :
    ∑ i : ι, ((S i).card - 1) ≤ ℋ.card :=
  card_le_of_hyperplane_cover_sdiff_singleton S p hp ℋ.val hH hcov hmiss

/-- **Sharpness of the Alon–Füredi Bound**: for any finite subsets $S_i \subseteq K$ over a field
$K$ and any grid point $p \in \prod_{i \in \iota} S_i$, the coordinate hyperplanes
$\{x \in K^\iota : x_i = s\}$ for $i \in \iota$ and $s \in S_i \setminus \{p_i\}$ form a `Finset`
of $\sum_{i \in \iota} (|S_i| - 1)$ affine hyperplanes covering
$\bigl(\prod_{i \in \iota} S_i\bigr) \setminus \{p\}$ while missing $p$. -/
theorem exists_hyperplane_cover_sdiff_singleton_card_eq
    {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset K) (p : ι → K) (hp : ∀ i, p i ∈ S i) :
    ∃ ℋ : Finset (AffineSubspace K (ι → K)),
      (∀ H ∈ ℋ, IsHyperplane H) ∧
      (∀ x ∈ Fintype.piFinset S, x ≠ p → ∃ H ∈ ℋ, x ∈ H) ∧
      (∀ H ∈ ℋ, p ∉ H) ∧
      ℋ.card = ∑ i : ι, ((S i).card - 1) := by
  classical
  let idxSet : Finset (Σ _ : ι, K) := Finset.univ.sigma fun i ↦ (S i).erase (p i)
  let coordHyp : (Σ _ : ι, K) → AffineSubspace K (ι → K) :=
    fun q ↦ linearFormSubspace (LinearMap.proj q.1) q.2
  have hproj_ne : ∀ i : ι, (LinearMap.proj i : (ι → K) →ₗ[K] K) ≠ 0 := by
    intro i h0
    have h1 : (LinearMap.proj i : (ι → K) →ₗ[K] K) (Pi.single i 1) = 0 := by simp [h0]
    simp at h1
  have hinj : Set.InjOn coordHyp idxSet := by
    intro ⟨i₁, s₁⟩ _ ⟨i₂, s₂⟩ _ heq
    by_cases hi : i₁ = i₂
    · subst hi
      have hx₁ : (fun _ : ι ↦ s₁) ∈ coordHyp ⟨i₁, s₁⟩ := rfl
      have hx₂ : (fun _ : ι ↦ s₁) ∈ coordHyp ⟨i₁, s₂⟩ := heq ▸ hx₁
      have hs : s₁ = s₂ := hx₂
      rw [hs]
    · exfalso
      let x : ι → K := Function.update (fun _ ↦ s₂ + 1) i₁ s₁
      have hx₁ : x ∈ coordHyp ⟨i₁, s₁⟩ := by
        change x i₁ = s₁
        simp [x]
      have hx₂ : x ∈ coordHyp ⟨i₂, s₂⟩ := heq ▸ hx₁
      have hx₂_eq : x i₂ = s₂ := hx₂
      simp only [x, Function.update_of_ne (Ne.symm hi)] at hx₂_eq
      exact one_ne_zero (add_left_cancel (hx₂_eq.trans (add_zero s₂).symm))
  refine ⟨idxSet.image coordHyp, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro H hH
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hH
    exact isHyperplane_linearFormSubspace (hproj_ne q.1) q.2
  · intro x hx hxp
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxp
    have hmem_idx : (⟨i, x i⟩ : Σ _ : ι, K) ∈ idxSet :=
      Finset.mem_sigma.mpr ⟨Finset.mem_univ i,
        Finset.mem_erase.mpr ⟨hi, Fintype.mem_piFinset.mp hx i⟩⟩
    exact ⟨coordHyp ⟨i, x i⟩, Finset.mem_image_of_mem coordHyp hmem_idx, rfl⟩
  · intro H hH hpH
    obtain ⟨⟨i, s⟩, hq_mem, rfl⟩ := Finset.mem_image.mp hH
    have hs : s ∈ (S i).erase (p i) := (Finset.mem_sigma.mp hq_mem).2
    have hps : p i = s := hpH
    exact (Finset.ne_of_mem_erase hs) hps.symm
  · rw [Finset.card_image_of_injOn hinj, Finset.card_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.card_erase_of_mem (hp i)

end AlonFuredi

/-! ### 4. Euclidean Specialization and Concrete Grid Witness -/

section Euclidean

/-- **Euclidean Alon–Füredi Hyperplane Covering Theorem**: for finite subsets
$S_i \subseteq \mathbb{R}$ ($i \in \mathrm{Fin}\,d$), a grid point $p \in \prod_{i} S_i$ in
`EuclideanSpace ℝ (Fin d)`, and a multiset $\mathcal{H}$ of affine hyperplanes in
`EuclideanSpace ℝ (Fin d)` covering $\bigl(\prod_i S_i\bigr) \setminus \{p\}$ while missing $p$,
one has $\sum_{i=0}^{d-1} (|S_i| - 1) \le |\mathcal{H}|$. -/
theorem card_le_of_hyperplane_cover_sdiff_singleton_euclidean
    {d : ℕ} (S : Fin d → Finset ℝ) (p : EuclideanSpace ℝ (Fin d))
    (hp : ∀ i, p i ∈ S i)
    (ℋ : Multiset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))))
    (hH : ∀ H ∈ ℋ, IsHyperplane H)
    (hcov : ∀ x : EuclideanSpace ℝ (Fin d), (∀ i, x i ∈ S i) → x ≠ p → ∃ H ∈ ℋ, x ∈ H)
    (hmiss : ∀ H ∈ ℋ, p ∉ H) :
    ∑ i : Fin d, ((S i).card - 1) ≤ ℋ.card := by
  let e : (Fin d → ℝ) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toAffineEquiv
  let ℋ' : Multiset (AffineSubspace ℝ (Fin d → ℝ)) :=
    ℋ.map fun H ↦ H.comap (e : (Fin d → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
  have hcard : ℋ'.card = ℋ.card := Multiset.card_map _ ℋ
  rw [← hcard]
  refine card_le_of_hyperplane_cover_sdiff_singleton S p.ofLp hp ℋ' ?_ ?_ ?_
  · intro H' hH'
    obtain ⟨H, hH_mem, rfl⟩ := Multiset.mem_map.mp hH'
    exact (isHyperplane_comap_affineEquiv_iff e H).mpr (hH H hH_mem)
  · intro x hx hxp
    have hne : e x ≠ p := fun heq ↦ hxp (by
      ext i
      exact congr_arg (fun w : EuclideanSpace ℝ (Fin d) ↦ w i) heq)
    obtain ⟨H, hH_mem, hxH⟩ := hcov (e x) (fun i ↦ Fintype.mem_piFinset.mp hx i) hne
    exact ⟨H.comap (e : (Fin d → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)),
      Multiset.mem_map_of_mem _ hH_mem, hxH⟩
  · intro H' hH' hpH'
    obtain ⟨H, hH_mem, rfl⟩ := Multiset.mem_map.mp hH'
    have he_p : e p.ofLp = p := rfl
    rw [_root_.AffineSubspace.mem_comap, AffineEquiv.coe_coe, he_p] at hpH'
    exact hmiss H hH_mem hpH'

/-- Sharpness of `card_le_of_hyperplane_cover_sdiff_singleton_euclidean` in
`EuclideanSpace ℝ (Fin d)`. -/
theorem exists_hyperplane_cover_sdiff_singleton_card_eq_euclidean
    {d : ℕ} (S : Fin d → Finset ℝ) (p : EuclideanSpace ℝ (Fin d))
    (hp : ∀ i, p i ∈ S i) :
    ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
      (∀ H ∈ ℋ, IsHyperplane H) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), (∀ i, x i ∈ S i) → x ≠ p → ∃ H ∈ ℋ, x ∈ H) ∧
      (∀ H ∈ ℋ, p ∉ H) ∧
      ℋ.card = ∑ i : Fin d, ((S i).card - 1) := by
  classical
  obtain ⟨ℋ₀, hH₀, hcov₀, hmiss₀, hcard₀⟩ :=
    exists_hyperplane_cover_sdiff_singleton_card_eq S p.ofLp hp
  let e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] (Fin d → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toAffineEquiv
  let f : AffineSubspace ℝ (Fin d → ℝ) → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
    fun H ↦ H.comap (e : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] (Fin d → ℝ))
  have hinj : Function.Injective f := by
    intro H₁ H₂ heq
    ext x
    have hx := SetLike.ext_iff.mp heq (e.symm x)
    simpa [f] using hx
  refine ⟨ℋ₀.image f, ?_, ?_, ?_, ?_⟩
  · intro H hH
    obtain ⟨H', hH', rfl⟩ := Finset.mem_image.mp hH
    exact (isHyperplane_comap_affineEquiv_iff e H').mpr (hH₀ H' hH')
  · intro x hx hxp
    have hne : x.ofLp ≠ p.ofLp := fun heq ↦ hxp (WithLp.ofLp_injective 2 heq)
    obtain ⟨H', hH', hxH'⟩ := hcov₀ x.ofLp (Fintype.mem_piFinset.mpr hx) hne
    exact ⟨f H', Finset.mem_image_of_mem f hH', hxH'⟩
  · intro H hH hpH
    obtain ⟨H', hH', rfl⟩ := Finset.mem_image.mp hH
    exact hmiss₀ H' hH' hpH
  · rw [Finset.card_image_of_injective _ hinj, hcard₀]

/-- Non-Boolean concrete grid witness: on the $3 \times 3$ rational grid $\{0, 1, 2\}^2 \subseteq
\mathbb{Q}^2$, there exists a family of $4$ affine hyperplanes covering $\{0, 1, 2\}^2 \setminus
\{0\}$ and missing $0$, while no multiset of at most $3$ affine hyperplanes missing $0$ covers
$\{0, 1, 2\}^2 \setminus \{0\}$. -/
theorem exists_hyperplane_cover_grid_fin_two_rat :
    let S : Fin 2 → Finset ℚ := fun _ ↦ ({0, 1, 2} : Finset ℚ)
    (∃ ℋ : Finset (AffineSubspace ℚ (Fin 2 → ℚ)),
      (∀ H ∈ ℋ, IsHyperplane H) ∧
      (∀ x ∈ Fintype.piFinset S, x ≠ 0 → ∃ H ∈ ℋ, x ∈ H) ∧
      (∀ H ∈ ℋ, (0 : Fin 2 → ℚ) ∉ H) ∧
      ℋ.card = 4) ∧
    ∀ ℋ : Multiset (AffineSubspace ℚ (Fin 2 → ℚ)),
      (∀ H ∈ ℋ, IsHyperplane H) →
      (∀ x ∈ Fintype.piFinset S, x ≠ 0 → ∃ H ∈ ℋ, x ∈ H) →
      (∀ H ∈ ℋ, (0 : Fin 2 → ℚ) ∉ H) →
      4 ≤ ℋ.card := by
  intro S
  have hp : ∀ i : Fin 2, (0 : Fin 2 → ℚ) i ∈ S i := fun _ ↦ by simp [S]
  have hsum : ∑ i : Fin 2, ((S i).card - 1) = 4 := by decide
  refine ⟨?_, fun ℋ hH hcov hmiss ↦ ?_⟩
  · obtain ⟨ℋ, h1, h2, h3, h4⟩ :=
      exists_hyperplane_cover_sdiff_singleton_card_eq S 0 hp
    exact ⟨ℋ, h1, h2, h3, h4.trans hsum⟩
  · have hle := card_le_of_hyperplane_cover_sdiff_singleton S 0 hp ℋ hH hcov hmiss
    omega

end Euclidean

end PaperLib.AffineSubspace
