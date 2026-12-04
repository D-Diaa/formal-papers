module

public import PaperLib.Algebra.Tropical.Valuation
public import PaperLib.Algebra.Tropical.ValuedSubspace

/-!
# Value-Group Coordinate Cubes, Torus Scaling, and Tabera's Codimension Induction

Building on `PaperLib.Algebra.Tropical.ValuedSubspace` and
`PaperLib.Algebra.Tropical.Valuation`, this module develops the coordinatewise torus scaling
infrastructure and Tabera's Gröbner-free codimension induction at weight zero:

1. **Coordinate Torus Scaling and Value-Group Coordinate Cubes** (`namespace AddValuation`):
   coordinatewise torus scaling `AddValuation.torusMulLinearEquiv` on subspaces,
   `Submodule.dotOrthogonal`, and `AddValuation.valuedLinearBendingLocus`, reducing membership in
   `AddValuation.tropValImage` at an arbitrary point $p \in \Gamma_v^\iota$ of the value-group
   coordinate cube `AddValuation.realValueGroupCube` to membership at $0$.
2. **Tabera's Gröbner-Free Codimension Induction at Weight Zero**
   (`AddValuation.zero_mem_tropValImage_of_forall_mem_valuedLinearBendingLocus`): over any field
   $K$ with `v : AddValuation K (WithTop ℝ)` and
   `[Infinite (IsLocalRing.ResidueField v.valuationSubring)]`, strong induction on
   $|\iota| + \dim_K(V^\perp)$ lifts weight $0$ to a unit torus vector in $V$, avoiding finitely
   many coordinate and relation hyperplanes over $k_v$ and using submaximal minor vanishing when
   $\dim_K(V^\perp) \ge 2$.

## Main declarations

* `AddValuation.realValueGroupCube`, `AddValuation.tropValImage_subset_realValueGroupCube`,
  `AddValuation.torusMulLinearEquiv`, `AddValuation.map_torusMulLinearEquiv_dotOrthogonal`,
  `AddValuation.mem_valuedLinearBendingLocus_add_iff`, `AddValuation.add_mem_tropValImage_iff`:
  the value-group coordinate cube $\Gamma_v^\iota \subseteq \mathbb{R}^\iota$, containment of
  `AddValuation.tropValImage`, and coordinatewise torus scaling equivalences.
* `AddValuation.zero_mem_tropValImage_of_forall_mem_valuedLinearBendingLocus`: Tabera's
  Gröbner-free codimension induction lifting weight zero over rank-one valued fields with infinite
  residue field.
-/

@[expose] public section

namespace AddValuation

section ValueGroupCubeAndScaling

variable {K : Type*} [Field K] {ι : Type*}

/-- The value-group coordinate cube
$\Gamma_v^\iota = \{ w : \iota \to \mathbb{R} \mid \forall i,\, w_i \in \Gamma_v \} \subseteq
\mathbb{R}^\iota$ of an additive field valuation $v : K \to \mathbb{R} \cup \{\infty\}$. -/
def realValueGroupCube (v : AddValuation K (WithTop ℝ)) : Set (ι → ℝ) :=
  {w : ι → ℝ | ∀ i : ι, w i ∈ v.realValueGroup}

/-- Membership characterization for `AddValuation.realValueGroupCube`. -/
@[simp, grind =]
lemma mem_realValueGroupCube_iff {v : AddValuation K (WithTop ℝ)} {w : ι → ℝ} :
    w ∈ v.realValueGroupCube ↔ ∀ i : ι, w i ∈ v.realValueGroup := Iff.rfl

/-- Explicit set-builder formula for `AddValuation.realValueGroupCube`. -/
lemma realValueGroupCube_def (v : AddValuation K (WithTop ℝ)) :
    (v.realValueGroupCube : Set (ι → ℝ)) = {w : ι → ℝ | ∀ i : ι, w i ∈ v.realValueGroup} := rfl

/-- `AddValuation.realValueGroupCube` equals the Cartesian product `Set.univ.pi` of copies of
`v.realValueGroup`. -/
lemma realValueGroupCube_eq_univ_pi (v : AddValuation K (WithTop ℝ)) :
    (v.realValueGroupCube : Set (ι → ℝ)) = Set.univ.pi fun _ : ι ↦ (v.realValueGroup : Set ℝ) := by
  ext w
  simp [realValueGroupCube]

/-- The zero vector belongs to `AddValuation.realValueGroupCube`. -/
lemma zero_mem_realValueGroupCube (v : AddValuation K (WithTop ℝ)) :
    (0 : ι → ℝ) ∈ v.realValueGroupCube :=
  fun _ ↦ v.realValueGroup.zero_mem

/-- Every torus valuation vector in `v.tropValImage S` has coordinates in `v.realValueGroup`. -/
theorem tropValImage_subset_realValueGroupCube (v : AddValuation K (WithTop ℝ))
    (S : Set (ι → K)) :
    v.tropValImage S ⊆ v.realValueGroupCube := by
  rintro w ⟨x, _, hxT, hvw⟩ i
  exact ⟨x i, hxT i, hvw i⟩

/-- Coordinatewise torus scaling linear equivalence $x \mapsto t \cdot x$ on $K^\iota$ associated
to a torus vector $t \in (K^\times)^\iota$. -/
def torusMulLinearEquiv {t : ι → K} (ht : IsInFieldTorus t) : (ι → K) ≃ₗ[K] (ι → K) where
  toFun x := t * x
  map_add' x y := mul_add t x y
  map_smul' c x := by
    ext i
    simp [mul_left_comm]
  invFun x := t⁻¹ * x
  left_inv x := by
    ext i
    simp [inv_mul_cancel_left₀ (ht i)]
  right_inv x := by
    ext i
    simp [mul_inv_cancel_left₀ (ht i)]

/-- Forward application of `AddValuation.torusMulLinearEquiv` multiplies coordinatewise by `t`. -/
@[simp, grind =]
lemma torusMulLinearEquiv_apply {t : ι → K} (ht : IsInFieldTorus t) (x : ι → K) :
    torusMulLinearEquiv ht x = t * x := rfl

/-- Inverse application of `AddValuation.torusMulLinearEquiv` multiplies coordinatewise by
`t⁻¹`. -/
@[simp, grind =]
lemma torusMulLinearEquiv_symm_apply {t : ι → K} (ht : IsInFieldTorus t) (x : ι → K) :
    (torusMulLinearEquiv ht).symm x = t⁻¹ * x := rfl

/-- The dot-orthogonal complement of a torus-scaled subspace $t \cdot V$ equals the inverse
torus-scaled complement $t^{-1} \cdot V^\perp$. -/
lemma map_torusMulLinearEquiv_dotOrthogonal [Fintype ι] {t : ι → K} (ht : IsInFieldTorus t)
    (V : Submodule K (ι → K)) :
    (V.map (torusMulLinearEquiv ht).toLinearMap).dotOrthogonal =
      V.dotOrthogonal.map (torusMulLinearEquiv ht.inv).toLinearMap := by
  ext r
  simp only [Submodule.mem_dotOrthogonal_iff, Submodule.mem_map, LinearEquiv.coe_coe,
    torusMulLinearEquiv_apply]
  constructor
  · intro hr
    refine ⟨t * r, fun x hx ↦ ?_, by ext i; simp [inv_mul_cancel_left₀ (ht i)]⟩
    have hdot : dotProduct x (t * r) = dotProduct (t * x) r := by
      simp only [dotProduct, Pi.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hdot]
    exact hr (t * x) ⟨x, hx, rfl⟩
  · rintro ⟨s, hs, rfl⟩ y ⟨x, hx, rfl⟩
    have hdot : dotProduct (t * x) (t⁻¹ * s) = dotProduct x s := by
      simp only [dotProduct, Pi.mul_apply, Pi.inv_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hti : t i ≠ 0 := ht i
      field_simp [hti]
    rw [hdot]
    exact hs x hx

/-- Translating a weight by $p = v(t)$ shifts membership in `AddValuation.valuedLinearBendingLocus`
by scaling the linear form $r$ to $t \cdot r$. -/
lemma mem_valuedLinearBendingLocus_add_iff (v : AddValuation K (WithTop ℝ)) {t : ι → K}
    {p w : ι → ℝ} (hp : ∀ i : ι, v (t i) = (p i : WithTop ℝ)) (r : ι → K) :
    w + p ∈ v.valuedLinearBendingLocus r ↔ w ∈ v.valuedLinearBendingLocus (t * r) := by
  have hfun : (fun i : ι ↦ v (r i) + ((w + p) i : WithTop ℝ)) =
      fun i : ι ↦ v ((t * r) i) + (w i : WithTop ℝ) := by
    ext i
    rw [Pi.add_apply, WithTop.coe_add, Pi.mul_apply, v.map_mul, hp i,
      add_comm (p i : WithTop ℝ) (v (r i)), add_assoc, add_comm (p i : WithTop ℝ) (w i : WithTop ℝ)]
  rw [mem_valuedLinearBendingLocus_iff, mem_valuedLinearBendingLocus_iff, hfun]

/-- Translating a weight by $p = v(t)$ shifts membership in `AddValuation.tropValImage` of a
subspace $V$ by scaling $V$ to $t^{-1} \cdot V$. -/
lemma add_mem_tropValImage_iff (v : AddValuation K (WithTop ℝ)) {t : ι → K}
    (ht : IsInFieldTorus t) {p w : ι → ℝ} (hp : ∀ i : ι, v (t i) = (p i : WithTop ℝ))
    (V : Submodule K (ι → K)) :
    w + p ∈ v.tropValImage (V : Set (ι → K)) ↔
      w ∈ v.tropValImage ((V.map (torusMulLinearEquiv ht.inv).toLinearMap : Submodule K (ι → K)) :
        Set (ι → K)) := by
  rw [mem_tropValImage_iff, mem_tropValImage_iff]
  constructor
  · rintro ⟨x, hxV, hxT, hvw⟩
    refine ⟨t⁻¹ * x, ⟨x, hxV, rfl⟩, ht.inv.mul hxT, fun i ↦ ?_⟩
    rw [Pi.mul_apply, Pi.inv_apply, v.map_mul, v.map_inv, hp i, hvw i, Pi.add_apply,
      WithTop.coe_add]
    change ((-p i : ℝ) : WithTop ℝ) + ((w i : WithTop ℝ) + (p i : WithTop ℝ)) =
      (w i : WithTop ℝ)
    rw [← WithTop.coe_add, ← WithTop.coe_add]
    exact congr_arg WithTop.some (by linarith)
  · rintro ⟨y, ⟨x, hxV, rfl⟩, hyT, hvw⟩
    change IsInFieldTorus (t⁻¹ * x) at hyT
    have hxT : IsInFieldTorus x := by
      have htx := ht.mul hyT
      convert htx using 1
      ext i
      simp [mul_inv_cancel_left₀ (ht i)]
    refine ⟨x, hxV, hxT, fun i ↦ ?_⟩
    have hyi := hvw i
    change v (t⁻¹ i * x i) = (w i : WithTop ℝ) at hyi
    have hmul : v (t i * (t⁻¹ i * x i)) = (p i : WithTop ℝ) + (w i : WithTop ℝ) := by
      rw [v.map_mul, hp i, hyi]
    have hcancel : t i * (t⁻¹ i * x i) = x i := mul_inv_cancel_left₀ (ht i) (x i)
    rw [hcancel] at hmul
    rw [hmul, Pi.add_apply, WithTop.coe_add, add_comm]

end ValueGroupCubeAndScaling

section ResidueLiftingHelpers

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ))

private lemma exists_lift_residue_ne_zero {u : IsLocalRing.ResidueField v.valuationSubring}
    (hu : u ≠ 0) :
    ∃ a : v.valuationSubring, IsLocalRing.residue v.valuationSubring a = u ∧
      v (a : K) = 0 ∧ (a : K) ≠ 0 := by
  obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective u
  have hnot_max : a ∉ IsLocalRing.maximalIdeal v.valuationSubring := by
    rw [← IsLocalRing.residue_eq_zero_iff, ha]
    exact hu
  have hva0 : v (a : K) = 0 := by
    rw [v.mem_maximalIdeal_valuationSubring_iff, not_lt] at hnot_max
    exact le_antisymm hnot_max a.2
  have hane : (a : K) ≠ 0 := by
    intro h0
    rw [h0, v.map_zero] at hva0
    exact WithTop.top_ne_zero hva0
  exact ⟨a, ha, hva0, hane⟩

private lemma val_eq_zero_and_ne_zero_of_residue_ne_zero {a : v.valuationSubring}
    (ha : IsLocalRing.residue v.valuationSubring a ≠ 0) :
    v (a : K) = 0 ∧ (a : K) ≠ 0 := by
  have hnot_max : a ∉ IsLocalRing.maximalIdeal v.valuationSubring :=
    (IsLocalRing.residue_eq_zero_iff a).not.mp ha
  rw [v.mem_maximalIdeal_valuationSubring_iff, not_lt] at hnot_max
  have hv0 : v (a : K) = 0 := le_antisymm hnot_max a.2
  refine ⟨hv0, fun h0 ↦ ?_⟩
  rw [h0, v.map_zero] at hv0
  exact WithTop.top_ne_zero hv0

end ResidueLiftingHelpers

section CodimensionInductionFin

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ))

private lemma codim_one_zero_mem_tropValImage
    [Infinite (IsLocalRing.ResidueField v.valuationSubring)] {n : ℕ}
    {V : Submodule K (Fin n → K)} (hcodim : Module.finrank K V.dotOrthogonal = 1)
    (hbend : ∀ r ∈ V.dotOrthogonal, r ≠ 0 → (0 : Fin n → ℝ) ∈ v.valuedLinearBendingLocus r) :
    (0 : Fin n → ℝ) ∈ v.tropValImage (V : Set (Fin n → K)) := by
  classical
  obtain ⟨r₀_sub, hr₀_sub_ne, hr₀_span⟩ := (finrank_eq_one_iff' (K := K)).mp hcodim
  let r₀ : Fin n → K := r₀_sub.1
  have hr₀_mem : r₀ ∈ V.dotOrthogonal := r₀_sub.2
  have hr₀_ne : r₀ ≠ 0 := fun h ↦ hr₀_sub_ne (Subtype.ext h)
  have hV_iff : ∀ x : Fin n → K, x ∈ V ↔ dotProduct r₀ x = 0 := by
    intro x
    rw [← Submodule.dotOrthogonal_dotOrthogonal V, Submodule.mem_dotOrthogonal_iff]
    refine ⟨fun hx ↦ hx r₀ hr₀_mem, fun hx u hu ↦ ?_⟩
    obtain ⟨c, hc⟩ := hr₀_span ⟨u, hu⟩
    have hu_eq : u = c • r₀ := congr_arg Subtype.val hc.symm
    rw [hu_eq, smul_dotProduct, hx, smul_zero]
  have hr₀_bend := hbend r₀ hr₀_mem hr₀_ne
  rw [mem_valuedLinearBendingLocus_iff, attainsMinTwice_iff] at hr₀_bend
  rcases hr₀_bend with ⟨i₀, i₁, hi01, hi0_top, hi_eq, hi_min⟩
  simp only [Pi.zero_apply, WithTop.coe_zero, add_zero] at hi0_top hi_eq hi_min
  have hri₀_ne : r₀ i₀ ≠ 0 := v.ne_top_iff.mp hi0_top
  let r : Fin n → K := (r₀ i₀)⁻¹ • r₀
  have hri : ∀ i : Fin n, 0 ≤ v (r i) := fun i ↦ by
    change 0 ≤ v ((r₀ i₀)⁻¹ * r₀ i)
    rw [v.map_mul, v.map_inv]
    cases hv0 : v (r₀ i₀) with
    | top => exact (hi0_top hv0).elim
    | coe c0 =>
      cases hvi : v (r₀ i) with
      | top => simp
      | coe ci =>
        have hle : c0 ≤ ci := WithTop.coe_le_coe.mp (by simpa [hv0, hvi] using hi_min i)
        change (0 : WithTop ℝ) ≤ ((-c0 : ℝ) : WithTop ℝ) + (ci : WithTop ℝ)
        rw [← WithTop.coe_add]
        exact WithTop.coe_le_coe.mpr (by linarith)
  have hri₀_one : r i₀ = 1 := inv_mul_cancel₀ hri₀_ne
  have hvr_i₁ : v (r i₁) = 0 := by
    change v ((r₀ i₀)⁻¹ * r₀ i₁) = 0
    rw [v.map_mul, v.map_inv, ← hi_eq, ← v.map_inv, ← v.map_mul, inv_mul_cancel₀ hri₀_ne,
      v.map_one]
  let rSub : Fin n → v.valuationSubring := fun i ↦ ⟨r i, hri i⟩
  let res := IsLocalRing.residue v.valuationSubring
  have hres_i₁ : res (rSub i₁) ≠ 0 := by
    intro h0
    have hpos := (v.mem_maximalIdeal_valuationSubring_iff (x := rSub i₁)).mp
      ((IsLocalRing.residue_eq_zero_iff _).mp h0)
    exact hpos.ne' hvr_i₁
  let S_rest : Finset (Fin n) := (Finset.univ.erase i₀).erase i₁
  let c_bar := ∑ i ∈ S_rest, res (rSub i)
  let bad : Finset (IsLocalRing.ResidueField v.valuationSubring) :=
    insert 0 {-(res (rSub i₁))⁻¹ * c_bar}
  obtain ⟨u₁, hu₁_not⟩ := Infinite.exists_notMem_finset bad
  have hu₁_ne0 : u₁ ≠ 0 := fun h ↦ hu₁_not (by simp [bad, h])
  have hu₁_ne_bad : u₁ ≠ -(res (rSub i₁))⁻¹ * c_bar := fun h ↦ hu₁_not (by simp [bad, h])
  obtain ⟨a₁, ha₁_res, ha₁_val, ha₁_ne⟩ := exists_lift_residue_ne_zero v hu₁_ne0
  let y : Fin n → v.valuationSubring := fun i ↦ if i = i₁ then a₁ else 1
  let sSub : v.valuationSubring := -(∑ i ∈ Finset.univ.erase i₀, rSub i * y i)
  have hs_res : res sSub ≠ 0 := by
    have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ :=
      Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i₁⟩
    have hsum_eq : ∑ i ∈ Finset.univ.erase i₀, res (rSub i * y i) =
        res (rSub i₁) * u₁ + c_bar := by
      rw [← Finset.add_sum_erase _ _ hi₁_mem]
      congr 1
      · have hy₁ : y i₁ = a₁ := by simp [y]
        rw [hy₁, res.map_mul]
        change res (rSub i₁) * IsLocalRing.residue v.valuationSubring a₁ = res (rSub i₁) * u₁
        rw [ha₁_res]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hii₁ : i ≠ i₁ := (Finset.mem_erase.mp hi).1
        simp [y, hii₁]
    intro h0
    have hsum0 : res (rSub i₁) * u₁ + c_bar = 0 := by
      have h1 : res sSub = -(∑ i ∈ Finset.univ.erase i₀, res (rSub i * y i)) := by
        simp [sSub]
      rw [h1, hsum_eq, neg_eq_zero] at h0
      exact h0
    apply hu₁_ne_bad
    have hmul : res (rSub i₁) * u₁ = -c_bar := eq_neg_of_add_eq_zero_left hsum0
    calc u₁
      _ = (res (rSub i₁))⁻¹ * (res (rSub i₁) * u₁) := by
        rw [inv_mul_cancel_left₀ hres_i₁]
      _ = -(res (rSub i₁))⁻¹ * c_bar := by
        rw [hmul, mul_neg, neg_mul]
  obtain ⟨hs_val, hs_ne⟩ := val_eq_zero_and_ne_zero_of_residue_ne_zero v hs_res
  let x : Fin n → K := fun i ↦ if i = i₀ then (sSub : K) else ((y i : v.valuationSubring) : K)
  refine ⟨x, ?_, ?_, ?_⟩
  · rw [SetLike.mem_coe, hV_iff]
    have hdot_r : dotProduct r x = 0 := by
      rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hx_i₀ : r i₀ * x i₀ = (sSub : K) := by simp [x, hri₀_one]
      have hx_rest : ∑ i ∈ Finset.univ.erase i₀, r i * x i = -(sSub : K) := by
        have hcoe : (sSub : K) = -(∑ i ∈ Finset.univ.erase i₀, r i * (y i : K)) := by
          simp [sSub, rSub]
        rw [hcoe, neg_neg]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hii₀ : i ≠ i₀ := Finset.ne_of_mem_erase hi
        simp [x, hii₀]
      rw [hx_i₀, hx_rest, add_neg_cancel]
    have hr₀_eq : r₀ = r₀ i₀ • r := by
      ext i
      change r₀ i = r₀ i₀ * ((r₀ i₀)⁻¹ * r₀ i)
      rw [mul_inv_cancel_left₀ hri₀_ne]
    rw [hr₀_eq, smul_dotProduct, hdot_r, smul_zero]
  · intro i
    by_cases hi₀ : i = i₀
    · subst hi₀
      simp [x, hs_ne]
    · by_cases hi₁ : i = i₁
      · subst hi₁
        simpa [x, hi₀, y] using ha₁_ne
      · simp [x, hi₀, y, hi₁]
  · intro i
    by_cases hi₀ : i = i₀
    · subst hi₀
      simp [x, hs_val]
    · by_cases hi₁ : i = i₁
      · subst hi₁
        simpa [x, hi₀, y] using ha₁_val
      · simp [x, hi₀, y, hi₁]

private def punctureProj {m : ℕ} (k : Fin (m + 1)) :
    (Fin (m + 1) → K) →ₗ[K] (Fin m → K) where
  toFun x j := x (k.succAbove j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma codim_ge_two_puncture_step
    {m : ℕ} {V : Submodule K (Fin (m + 1) → K)} (k : Fin (m + 1))
    (hek : Pi.single k (1 : K) ∈ V)
    (hbend : ∀ r ∈ V.dotOrthogonal, r ≠ 0 →
      (0 : Fin (m + 1) → ℝ) ∈ v.valuedLinearBendingLocus r)
    (ih : ∀ (V' : Submodule K (Fin m → K)),
      m + Module.finrank K V'.dotOrthogonal < (m + 1) + Module.finrank K V.dotOrthogonal →
      (∀ r' ∈ V'.dotOrthogonal, r' ≠ 0 → (0 : Fin m → ℝ) ∈ v.valuedLinearBendingLocus r') →
      (0 : Fin m → ℝ) ∈ v.tropValImage (V' : Set (Fin m → K))) :
    (0 : Fin (m + 1) → ℝ) ∈ v.tropValImage (V : Set (Fin (m + 1) → K)) := by
  let proj := punctureProj (K := K) k
  let V' : Submodule K (Fin m → K) := V.map proj
  let liftRel : (Fin m → K) →ₗ[K] (Fin (m + 1) → K) :=
    { toFun := fun r' ↦ ∑ j : Fin m, r' j • Pi.single (k.succAbove j) (1 : K)
      map_add' := fun a b ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_smul] }
  have hlift_succAbove : ∀ (r' : Fin m → K) (j : Fin m),
      liftRel r' (k.succAbove j) = r' j := fun r' j ↦ by
    simp only [liftRel, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hjj'
      rw [Pi.single_eq_of_ne' (Fin.succAbove_right_injective.ne hjj') 1, mul_zero]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  have hlift_k : ∀ r' : Fin m → K, liftRel r' k = 0 := fun r' ↦ by
    simp only [liftRel, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Pi.single_eq_of_ne (Fin.succAbove_ne k j).symm, mul_zero]
  have hlift_inj : Function.Injective liftRel := fun r₁ r₂ heq ↦ by
    ext j
    rw [← hlift_succAbove r₁ j, ← hlift_succAbove r₂ j, heq]
  have hlift_dot : ∀ (r' : Fin m → K) (x : Fin (m + 1) → K),
      dotProduct x (liftRel r') = dotProduct (proj x) r' := fun r' x ↦ by
    rw [dotProduct, Fin.sum_univ_succAbove _ k, hlift_k, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hlift_succAbove]
    rfl
  have hmap_orth : V'.dotOrthogonal.map liftRel ≤ V.dotOrthogonal := by
    rintro r ⟨r', hr', rfl⟩ x hx
    rw [hlift_dot]
    exact hr' (proj x) ⟨x, hx, rfl⟩
  have hfinrank_le : Module.finrank K V'.dotOrthogonal ≤ Module.finrank K V.dotOrthogonal := by
    have hinj_sub : Function.Injective (liftRel.domRestrict V'.dotOrthogonal) :=
      fun a b h ↦ Subtype.ext (hlift_inj h)
    have hrange : (liftRel.domRestrict V'.dotOrthogonal).range = V'.dotOrthogonal.map liftRel := by
      ext y
      simp
    rw [← LinearMap.finrank_range_of_inj hinj_sub, hrange]
    exact Submodule.finrank_mono hmap_orth
  have hlt : m + Module.finrank K V'.dotOrthogonal <
      (m + 1) + Module.finrank K V.dotOrthogonal := by omega
  have hbend' : ∀ r' ∈ V'.dotOrthogonal, r' ≠ 0 →
      (0 : Fin m → ℝ) ∈ v.valuedLinearBendingLocus r' := by
    intro r' hr' hr'0
    have hl_mem : liftRel r' ∈ V.dotOrthogonal := hmap_orth ⟨r', hr', rfl⟩
    have hl_ne : liftRel r' ≠ 0 := fun h0 ↦ hr'0 (hlift_inj (h0.trans liftRel.map_zero.symm))
    have hb := hbend (liftRel r') hl_mem hl_ne
    rw [mem_valuedLinearBendingLocus_iff, attainsMinTwice_iff] at hb ⊢
    rcases hb with ⟨i₁, i₂, hi12, hi1_top, hi_eq, hi_min⟩
    simp only [Pi.zero_apply, WithTop.coe_zero, add_zero] at hi1_top hi_eq hi_min ⊢
    have hi₁_ne_k : i₁ ≠ k := fun hik ↦ hi1_top (by rw [hik, hlift_k, v.map_zero])
    have hi₂_ne_k : i₂ ≠ k := fun hik ↦
      hi1_top (by rw [hi_eq, hik, hlift_k, v.map_zero])
    obtain ⟨j₁, rfl⟩ := Fin.exists_succAbove_eq hi₁_ne_k
    obtain ⟨j₂, rfl⟩ := Fin.exists_succAbove_eq hi₂_ne_k
    have hj12 : j₁ ≠ j₂ := fun h ↦ hi12 (congr_arg k.succAbove h)
    rw [hlift_succAbove] at hi1_top
    rw [hlift_succAbove, hlift_succAbove] at hi_eq
    refine ⟨j₁, j₂, hj12, hi1_top, hi_eq, fun j ↦ ?_⟩
    simpa only [hlift_succAbove] using hi_min (k.succAbove j)
  obtain ⟨x', ⟨y, hyV, rfl⟩, hx'T, hx'v⟩ := ih V' hlt hbend'
  let x : Fin (m + 1) → K := y + (1 - y k) • Pi.single k 1
  have hxV : x ∈ V := V.add_mem hyV (V.smul_mem (1 - y k) hek)
  have hxk : x k = 1 := by simp [x]
  have hx_succ : ∀ j : Fin m, x (k.succAbove j) = proj y j := fun j ↦ by
    have hne : k.succAbove j ≠ k := Fin.succAbove_ne k j
    change y (k.succAbove j) + (1 - y k) * (Pi.single k (1 : K) : Fin (m + 1) → K) (k.succAbove j) =
      y (k.succAbove j)
    rw [Pi.single_eq_of_ne hne, mul_zero, add_zero]
  refine ⟨x, hxV, ?_, ?_⟩
  · intro i
    by_cases hik : i = k
    · rw [hik, hxk]
      exact one_ne_zero
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
      rw [hx_succ]
      exact hx'T j
  · intro i
    by_cases hik : i = k
    · rw [hik, hxk, v.map_one, Pi.zero_apply, WithTop.coe_zero]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
      rw [hx_succ]
      exact hx'v j

private lemma exists_two_nonneg_diag_of_finrank_le_sub_two {n : ℕ}
    {V : Submodule K (Fin n → K)} (hcodim : 2 ≤ Module.finrank K V.dotOrthogonal)
    (u : Fin n → Fin n → K) (huV : ∀ k : Fin n, u k ∈ V)
    (hu_off : ∀ k j : Fin n, j ≠ k → v (u k j) = 0) :
    ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ 0 ≤ v (u i₁ i₁) ∧ 0 ≤ v (u i₂ i₂) := by
  classical
  have hdim_sum := Submodule.finrank_add_finrank_dotOrthogonal V
  rw [Fintype.card_fin] at hdim_sum
  have hn_ge2 : 2 ≤ n := by omega
  let S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ v (u k k) < 0)
  have hcard_S : S.card + 2 ≤ n := by
    by_contra hbig
    have hlin : LinearIndependent K (fun k : S ↦ (⟨u k.1, huV k.1⟩ : V)) := by
      have hukk_ne : ∀ k : S, u k.1 k.1 ≠ 0 := fun k h0 ↦ by
        have hlt := (Finset.mem_filter.mp k.2).2
        rw [h0, v.map_zero] at hlt
        exact not_top_lt hlt
      let M_sub : Matrix S S v.valuationSubring := Matrix.of fun a b ↦
        ⟨(u a.1 a.1)⁻¹ * u a.1 b.1, by
          rw [v.mem_valuationSubring_iff]
          by_cases hab : a = b
          · subst hab
            rw [inv_mul_cancel₀ (hukk_ne a), v.map_one]
          · have hne_val : b.1 ≠ a.1 := fun h ↦ hab (Subtype.ext h.symm)
            rw [v.map_mul, v.map_inv, hu_off a.1 b.1 hne_val, add_zero]
            have hlt := (Finset.mem_filter.mp a.2).2
            cases hv : v (u a.1 a.1) with
            | top => exact (v.ne_top_iff.mpr (hukk_ne a) hv).elim
            | coe c =>
              rw [hv] at hlt
              have hc : c < 0 := WithTop.coe_lt_coe.mp hlt
              change (0 : WithTop ℝ) ≤ ((-c : ℝ) : WithTop ℝ)
              exact WithTop.coe_le_coe.mpr (by linarith)⟩
      let res := IsLocalRing.residue v.valuationSubring
      have hmap_one : res.mapMatrix M_sub = 1 := by
        ext a b
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply, M_sub,
          Matrix.of_apply]
        by_cases hab : a = b
        · subst hab
          have h1 : (⟨(u a.1 a.1)⁻¹ * u a.1 a.1,
              by rw [v.mem_valuationSubring_iff, inv_mul_cancel₀ (hukk_ne a), v.map_one]⟩ :
              v.valuationSubring) = 1 := Subtype.ext (inv_mul_cancel₀ (hukk_ne a))
          rw [h1, res.map_one]; simp
        · simp only [hab, ↓reduceIte]
          rw [IsLocalRing.residue_eq_zero_iff, v.mem_maximalIdeal_valuationSubring_iff]
          have hne_val : b.1 ≠ a.1 := fun h ↦ hab (Subtype.ext h.symm)
          change 0 < v ((u a.1 a.1)⁻¹ * u a.1 b.1)
          rw [v.map_mul, v.map_inv, hu_off a.1 b.1 hne_val, add_zero]
          have hlt := (Finset.mem_filter.mp a.2).2
          cases hv : v (u a.1 a.1) with
          | top => exact (v.ne_top_iff.mpr (hukk_ne a) hv).elim
          | coe c =>
            rw [hv] at hlt
            have hc : c < 0 := WithTop.coe_lt_coe.mp hlt
            change (0 : WithTop ℝ) < ((-c : ℝ) : WithTop ℝ)
            exact WithTop.coe_lt_coe.mpr (by linarith)
      have hdet_res : res M_sub.det = 1 := by
        rw [res.map_det, hmap_one, Matrix.det_one]
      have hdet_sub_ne : M_sub.det ≠ 0 := by
        intro h0
        rw [h0, res.map_zero] at hdet_res
        exact one_ne_zero hdet_res.symm
      let M_K : Matrix S S K := (v.valuationSubring.subtype).mapMatrix M_sub
      have hdet_K_ne : M_K.det ≠ 0 := by
        rw [← (v.valuationSubring.subtype).map_det]
        exact fun h0 ↦ hdet_sub_ne (Subtype.ext h0)
      have hli_scaled := Matrix.linearIndependent_rows_of_det_ne_zero hdet_K_ne
      rw [linearIndependent_iff'] at hli_scaled ⊢
      intro s c hc k hk
      have hrel_S : ∑ a ∈ s, (c a * u a.1 a.1) • M_K a = 0 := by
        ext b
        have hcb := congr_arg (fun w : V ↦ (w : Fin n → K) b.1) hc
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at hcb
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, M_K,
          RingHom.mapMatrix_apply, Matrix.map_apply, M_sub, Matrix.of_apply,
          ValuationSubring.subtype_apply]
        rw [← hcb]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [mul_assoc, mul_inv_cancel_left₀ (hukk_ne a)]
      have hca_zero := hli_scaled s (fun a ↦ c a * u a.1 a.1) hrel_S k hk
      exact (mul_eq_zero.mp hca_zero).resolve_right (hukk_ne k)
    have hle_finrank : Fintype.card S ≤ Module.finrank K V :=
      hlin.fintype_card_le_finrank
    rw [Fintype.card_coe] at hle_finrank
    omega
  let T : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ 0 ≤ v (u k k))
  have hcompl : S ∪ T = Finset.univ := by
    ext k
    simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_ge (v (u k k)) 0
  have hcard_T : 2 ≤ T.card := by
    have hu := Finset.card_union_le S T
    rw [hcompl, Finset.card_fin] at hu
    omega
  rw [← Nat.lt_iff_add_one_le, Finset.one_lt_card_iff] at hcard_T
  rcases hcard_T with ⟨i₁, i₂, hi₁, hi₂, hne⟩
  exact ⟨i₁, i₂, hne, (Finset.mem_filter.mp hi₁).2, (Finset.mem_filter.mp hi₂).2⟩

private lemma codim_ge_two_generic_step
    [Infinite (IsLocalRing.ResidueField v.valuationSubring)] {n : ℕ}
    {V : Submodule K (Fin n → K)} (hcodim : 2 ≤ Module.finrank K V.dotOrthogonal)
    (hno_single : ∀ k : Fin n, Pi.single k (1 : K) ∉ V)
    (hbend : ∀ r ∈ V.dotOrthogonal, r ≠ 0 → (0 : Fin n → ℝ) ∈ v.valuedLinearBendingLocus r)
    (ih : ∀ (W : Submodule K (Fin n → K)),
      n + Module.finrank K W.dotOrthogonal < n + Module.finrank K V.dotOrthogonal →
      (∀ r ∈ W.dotOrthogonal, r ≠ 0 → (0 : Fin n → ℝ) ∈ v.valuedLinearBendingLocus r) →
      (0 : Fin n → ℝ) ∈ v.tropValImage (W : Set (Fin n → K))) :
    (0 : Fin n → ℝ) ∈ v.tropValImage (V : Set (Fin n → K)) := by
  classical
  have hex_u : ∀ k : Fin n, ∃ u : Fin n → K, u ∈ V ∧ ∀ j : Fin n, j ≠ k → v (u j) = 0 := by
    intro k
    let E_k : Submodule K (Fin n → K) := K ∙ Pi.single k (1 : K)
    let W_k : Submodule K (Fin n → K) := V ⊔ E_k
    have hne_ek : (Pi.single k (1 : K) : Fin n → K) ≠ 0 :=
      fun h0 ↦ one_ne_zero (by
        have hk0 := congr_fun h0 k
        rw [Pi.single_eq_same, Pi.zero_apply] at hk0
        exact hk0)
    have hinf_bot : V ⊓ E_k = ⊥ := by
      rw [eq_bot_iff]
      intro y ⟨hyV, hyE⟩
      rcases Submodule.mem_span_singleton.mp hyE with ⟨c, rfl⟩
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        have h1 : Pi.single k (1 : K) = c⁻¹ • (c • Pi.single k (1 : K)) := by
          rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        exact hno_single k (h1 ▸ V.smul_mem c⁻¹ hyV)
    have hfinrank_Wk : Module.finrank K W_k = Module.finrank K V + 1 := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq V E_k
      have hf0 : Module.finrank K (⊥ : Submodule K (Fin n → K)) = 0 := by simp
      rw [hinf_bot, hf0, add_zero, finrank_span_singleton hne_ek] at hsup
      exact hsup
    have hlt_Wk : n + Module.finrank K W_k.dotOrthogonal <
        n + Module.finrank K V.dotOrthogonal := by
      have h1 := Submodule.finrank_add_finrank_dotOrthogonal V
      have h2 := Submodule.finrank_add_finrank_dotOrthogonal W_k
      rw [Fintype.card_fin] at h1 h2
      omega
    have hbend_Wk : ∀ r ∈ W_k.dotOrthogonal, r ≠ 0 →
        (0 : Fin n → ℝ) ∈ v.valuedLinearBendingLocus r :=
      fun r hr hr0 ↦ hbend r (Submodule.dotOrthogonal_anti le_sup_left hr) hr0
    obtain ⟨w, hwW, _, hwv⟩ := ih W_k hlt_Wk hbend_Wk
    rcases Submodule.mem_sup.mp hwW with ⟨u, huV, z, hzE, rfl⟩
    rcases Submodule.mem_span_singleton.mp hzE with ⟨c, rfl⟩
    refine ⟨u, huV, fun j hjk ↦ ?_⟩
    have hz0 : (c • Pi.single k (1 : K)) j = 0 := by simp [Pi.single_eq_of_ne hjk]
    have hwj := hwv j
    simpa [hz0] using hwj
  choose u huV hu_off using hex_u
  obtain ⟨i₁, i₂, hi12, hi₁_nn, hi₂_nn⟩ :=
    exists_two_nonneg_diag_of_finrank_le_sub_two v hcodim u huV hu_off
  have hu1_nn : ∀ j : Fin n, 0 ≤ v (u i₁ j) := fun j ↦ by
    by_cases hj : j = i₁
    · exact hj ▸ hi₁_nn
    · exact (hu_off i₁ j hj).ge
  have hu2_nn : ∀ j : Fin n, 0 ≤ v (u i₂ j) := fun j ↦ by
    by_cases hj : j = i₂
    · exact hj ▸ hi₂_nn
    · exact (hu_off i₂ j hj).ge
  let u1Sub : Fin n → v.valuationSubring := fun j ↦ ⟨u i₁ j, hu1_nn j⟩
  let u2Sub : Fin n → v.valuationSubring := fun j ↦ ⟨u i₂ j, hu2_nn j⟩
  let res := IsLocalRing.residue v.valuationSubring
  let bad : Finset (IsLocalRing.ResidueField v.valuationSubring) :=
    insert 0 (Finset.univ.image (fun j : Fin n ↦ -res (u1Sub j) * (res (u2Sub j))⁻¹))
  obtain ⟨lam_bar, hlam_not⟩ := Infinite.exists_notMem_finset bad
  have hlam_ne0 : lam_bar ≠ 0 := fun h ↦ hlam_not (by simp [bad, h])
  obtain ⟨lamSub, hlam_res, _, _⟩ := exists_lift_residue_ne_zero v hlam_ne0
  let xSub : Fin n → v.valuationSubring := fun j ↦ u1Sub j + lamSub * u2Sub j
  have hx_res_ne : ∀ j : Fin n, res (xSub j) ≠ 0 := fun j ↦ by
    have hres_eq : res (xSub j) = res (u1Sub j) + lam_bar * res (u2Sub j) := by
      change res (u1Sub j + lamSub * u2Sub j) = res (u1Sub j) + lam_bar * res (u2Sub j)
      rw [res.map_add, res.map_mul]
      change res (u1Sub j) + IsLocalRing.residue v.valuationSubring lamSub * res (u2Sub j) =
        res (u1Sub j) + lam_bar * res (u2Sub j)
      rw [hlam_res]
    rw [hres_eq]
    by_cases h20 : res (u2Sub j) = 0
    · rw [h20, mul_zero, add_zero]
      have hj_eq_i₂ : j = i₂ := by
        by_contra hj_ne
        have hv0 := hu_off i₂ j hj_ne
        have hpos := (v.mem_maximalIdeal_valuationSubring_iff (x := u2Sub j)).mp
          ((IsLocalRing.residue_eq_zero_iff _).mp h20)
        exact hpos.ne' hv0
      intro h10
      rw [hj_eq_i₂] at h10
      have hv0 := hu_off i₁ i₂ hi12.symm
      have hpos := (v.mem_maximalIdeal_valuationSubring_iff (x := u1Sub i₂)).mp
        ((IsLocalRing.residue_eq_zero_iff _).mp h10)
      exact hpos.ne' hv0
    · intro hsum0
      apply hlam_not
      rw [Finset.mem_insert, Finset.mem_image]
      refine Or.inr ⟨j, Finset.mem_univ j, ?_⟩
      have hmul : lam_bar * res (u2Sub j) = -res (u1Sub j) :=
        eq_neg_of_add_eq_zero_right hsum0
      calc -res (u1Sub j) * (res (u2Sub j))⁻¹
        _ = (lam_bar * res (u2Sub j)) * (res (u2Sub j))⁻¹ := by rw [hmul]
        _ = lam_bar := mul_inv_cancel_right₀ h20 lam_bar
  let x : Fin n → K := fun j ↦ (xSub j : K)
  have hx_eq : x = u i₁ + (lamSub : K) • u i₂ := by
    ext j
    simp [x, xSub, u1Sub, u2Sub]
  refine ⟨x, hx_eq ▸ V.add_mem (huV i₁) (V.smul_mem (lamSub : K) (huV i₂)),
    fun j ↦ (val_eq_zero_and_ne_zero_of_residue_ne_zero v (hx_res_ne j)).2,
    fun j ↦ ?_⟩
  simpa using (val_eq_zero_and_ne_zero_of_residue_ne_zero v (hx_res_ne j)).1

private lemma zero_mem_tropValImage_fin
    [Infinite (IsLocalRing.ResidueField v.valuationSubring)] :
    ∀ (N n : ℕ) (V : Submodule K (Fin n → K)),
      n + Module.finrank K V.dotOrthogonal = N →
      (∀ r ∈ V.dotOrthogonal, r ≠ 0 → (0 : Fin n → ℝ) ∈ v.valuedLinearBendingLocus r) →
      (0 : Fin n → ℝ) ∈ v.tropValImage (V : Set (Fin n → K)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro n V hN hbend
    by_cases hc0 : Module.finrank K V.dotOrthogonal = 0
    · have hbot : V.dotOrthogonal = ⊥ := Submodule.finrank_eq_zero.mp hc0
      have hV_top : V = ⊤ := by
        rw [← Submodule.dotOrthogonal_dotOrthogonal V, hbot, Submodule.dotOrthogonal_bot]
      refine ⟨fun _ ↦ 1, by simp [hV_top], fun _ ↦ one_ne_zero, fun _ ↦ ?_⟩
      simp
    · by_cases hc1 : Module.finrank K V.dotOrthogonal = 1
      · exact codim_one_zero_mem_tropValImage v hc1 hbend
      · have hc2 : 2 ≤ Module.finrank K V.dotOrthogonal := by omega
        by_cases hex_e : ∃ k : Fin n, Pi.single k (1 : K) ∈ V
        · rcases hex_e with ⟨k, hek⟩
          cases n with
          | zero => exact Fin.elim0 k
          | succ m =>
            exact codim_ge_two_puncture_step v k hek hbend
              (fun V' hlt hbend' ↦ ih (m + Module.finrank K V'.dotOrthogonal) (hN ▸ hlt)
                m V' rfl hbend')
        · push Not at hex_e
          exact codim_ge_two_generic_step v hc2 hex_e hbend
            (fun W hlt hbendW ↦ ih (n + Module.finrank K W.dotOrthogonal) (hN ▸ hlt)
              n W rfl hbendW)

end CodimensionInductionFin

section ZeroWeightLifting

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ)) {ι : Type*} [Fintype ι]

/-- **Tabera's Lifting Theorem at Weight Zero**: over a rank-one valued field $(K, v)$ whose
residue field $k_v = \mathcal{O}_v / \mathfrak{m}_v$ is infinite, if $0 \in V(\mathrm{trop}_v(r))$
for every nonzero $r \in V^\perp$, then $0 \in \mathrm{trop}_v(V)$. -/
theorem zero_mem_tropValImage_of_forall_mem_valuedLinearBendingLocus
    [Infinite (IsLocalRing.ResidueField v.valuationSubring)]
    (V : Submodule K (ι → K))
    (hbend : ∀ r ∈ V.dotOrthogonal, r ≠ 0 → (0 : ι → ℝ) ∈ v.valuedLinearBendingLocus r) :
    (0 : ι → ℝ) ∈ v.tropValImage (V : Set (ι → K)) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eL : (ι → K) ≃ₗ[K] (Fin (Fintype.card ι) → K) := LinearEquiv.funCongrLeft K K e.symm
  let V_fin : Submodule K (Fin (Fintype.card ι) → K) := V.map eL.toLinearMap
  have hbend_fin : ∀ r' ∈ V_fin.dotOrthogonal, r' ≠ 0 →
      (0 : Fin (Fintype.card ι) → ℝ) ∈ v.valuedLinearBendingLocus r' := by
    intro r' hr' hr'0
    let r : ι → K := r' ∘ e
    have hr_mem : r ∈ V.dotOrthogonal := by
      intro x hx
      have hdot : dotProduct x r = dotProduct (eL x) r' := by
        rw [dotProduct, dotProduct, ← e.sum_comp]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [r, eL]
      rw [hdot]
      exact hr' (eL x) ⟨x, hx, rfl⟩
    have hr0 : r ≠ 0 := fun h0 ↦ hr'0 (by ext j; simpa [r] using congr_fun h0 (e.symm j))
    have hb := hbend r hr_mem hr0
    rw [mem_valuedLinearBendingLocus_iff, attainsMinTwice_iff] at hb ⊢
    rcases hb with ⟨i₁, i₂, hi12, hi1_top, hi_eq, hi_min⟩
    refine ⟨e i₁, e i₂, e.injective.ne hi12, ?_, ?_, fun j ↦ ?_⟩
    · simpa [r] using hi1_top
    · simpa [r] using hi_eq
    · simpa [r] using hi_min (e.symm j)
  obtain ⟨y, ⟨x, hxV, rfl⟩, hyT, hyv⟩ :=
    zero_mem_tropValImage_fin v (Fintype.card ι + Module.finrank K V_fin.dotOrthogonal)
      (Fintype.card ι) V_fin rfl hbend_fin
  refine ⟨x, hxV, fun i ↦ ?_, fun i ↦ ?_⟩
  · simpa [eL] using hyT (e i)
  · simpa [eL] using hyv (e i)

end ZeroWeightLifting

end AddValuation
