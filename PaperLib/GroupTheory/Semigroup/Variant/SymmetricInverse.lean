module

public import PaperLib.GroupTheory.Semigroup.InverseStructure
public import PaperLib.GroupTheory.Semigroup.Variant.Basic
public import PaperLib.GroupTheory.InverseSemigroup.SymmetricInverse.Monoid

/-!
# Local Subsemigroups and Sandwich Variants of Symmetric Inverse Monoids

This module develops the structure, cardinality, reciprocity, and isomorphism classification of
local subsemigroups $\alpha \mathcal{I}_n \alpha$ and Hickey sandwich variants $\mathcal{I}_r^c$ of
symmetric inverse monoids (`InverseSemigroup.PartialPerm X` and
`PaperLib.SymmetricInverseMonoid n`).

## Main declarations

- `PaperLib.InverseSemigroup.PartialPerm.domEquivRan`,
  `PaperLib.InverseSemigroup.PartialPerm.rank`,
  `PaperLib.InverseSemigroup.PartialPerm.equivCongr`,
  `PaperLib.InverseSemigroup.PartialPerm.mem_localSubsemigroup_iff`,
  `PaperLib.InverseSemigroup.PartialPerm.localSubsemigroupPartialIdMulEquiv`: domain-to-range
  bijection, rank, conjugation transport, local subsemigroup membership, and partial-identity
  compression $\mathrm{id}_A \mathcal{I}(X) \mathrm{id}_A \simeq_* \mathcal{I}(A)$ for arbitrary
  sets $X$.
- `PaperLib.SymmetricInverseMonoid.mulEquivPartialPerm`,
  `PaperLib.SymmetricInverseMonoid.instBot`,
  `PaperLib.SymmetricInverseMonoid.idempotents_eq_range_partialId`,
  `PaperLib.SymmetricInverseMonoid.isIdempotentElem_iff_exists_partialId`,
  `PaperLib.SymmetricInverseMonoid.rank`,
  `PaperLib.SymmetricInverseMonoid.rank_sq_eq_natCard_dom_inter_ran`,
  `PaperLib.SymmetricInverseMonoid.isUnit_iff_rank_eq`: canonical isomorphism
  $\mathcal{I}_n \simeq_* \mathcal{I}(\mathrm{Fin}\,n)$, empty partial bijection $\bot$, idempotent
  classification, and rank API on $\mathcal{I}_n$.
- `PaperLib.SymmetricInverseMonoid.card_eq_sum`,
  `PaperLib.SymmetricInverseMonoid.mem_localSubsemigroup_iff`,
  `PaperLib.SymmetricInverseMonoid.natCard_localSubsemigroup`,
  `PaperLib.SymmetricInverseMonoid.natCard_localSubsemigroup_eq_sum`: combinatorial cardinality
  formula $\lvert \mathcal{I}_m \rvert = \sum_{k=0}^m \binom{m}{k}^2 k!$ and local subsemigroup
  cardinality.
- `PaperLib.SymmetricInverseMonoid.localSubsemigroupPartialIdMulEquiv`,
  `PaperLib.SymmetricInverseMonoid.localSubsemigroup_eq_top_of_rank_eq`,
  `PaperLib.SymmetricInverseMonoid.nonempty_localSubsemigroup_mulEquiv_self`,
  `PaperLib.SymmetricInverseMonoid.dom_eq_ran_of_rank_sq_eq`,
  `PaperLib.SymmetricInverseMonoid.localSubsemigroupMulEquivPartialPermRan`,
  `PaperLib.SymmetricInverseMonoid.exists_variant_mulEquiv_localSubsemigroup`,
  `PaperLib.SymmetricInverseMonoid.exists_localSubsemigroup_mulEquiv_variant`,
  `PaperLib.SymmetricInverseMonoid.exists_localSubsemigroup_mulEquiv_iff_exists_variant`:
  partial-identity compression, full-rank and equal-square-rank cases, East's bidirectional
  local-variant reciprocity, and coincidence of isomorphism classes of local subsemigroups and
  variants.
- `PaperLib.SymmetricInverseMonoid.nonempty_variant_mulEquiv_iff_rank_eq`,
  `PaperLib.SymmetricInverseMonoid.nonempty_localSubsemigroup_mulEquiv_iff`,
  `PaperLib.SymmetricInverseMonoid.exists_rank_and_rank_sq_eq`,
  `PaperLib.SymmetricInverseMonoid.twoSidedSet_partialId_zero_one_ne`,
  `PaperLib.SymmetricInverseMonoid.exists_rank_two_not_localSubsemigroup_mulEquiv`: Tsyaputa's
  variant isomorphism theorem, local subsemigroup classification, realization of squared-rank
  invariants, and concrete sharpness witnesses on $\mathcal{I}_2$ and $\mathcal{I}_3$.

## References

- J. B. Hickey, *Semigroups under a sandwich operation*, Proc. Edinburgh Math. Soc. (1983).
- T. A. Khan and M. V. Lawson, *Variants of regular semigroups*, Semigroup Forum (2001).
- S. L. Lipscomb, *Symmetric Inverse Semigroups*, Mathematical Surveys and Monographs, vol. 46,
  American Mathematical Society (1996).
- M. V. Lawson, *Inverse Semigroups: The Theory of Partial Symmetries*, World Scientific (1998).
-/

public section

namespace PaperLib

/-! ### 1. Rank, Conjugation Transport, and Compression on `InverseSemigroup.PartialPerm` -/

namespace InverseSemigroup.PartialPerm

open _root_.InverseSemigroup (PartialPerm)
open _root_.InverseSemigroup.PartialPerm

section RankAndCompression
variable {X Y : Type*}

/-- Canonical bijection $\mathrm{dom}(\alpha) \simeq \mathrm{ran}(\alpha)$ induced by evaluating a
partial bijection $\alpha \in \mathcal{I}(X)$ on its domain. -/
@[expose] def domEquivRan (α : PartialPerm X) : α.dom ≃ α.ran where
  toFun x := ⟨(α.toPEquiv x.1).get x.2,
    mem_ran_iff.mpr ⟨x.1, Option.mem_def.mpr (Option.some_get x.2).symm⟩⟩
  invFun y := ⟨(α.toPEquiv.symm y.1).get y.2, mem_dom_iff.mpr ⟨y.1,
    (PEquiv.mem_iff_mem α.toPEquiv).mp (Option.mem_def.mpr (Option.some_get y.2).symm)⟩⟩
  left_inv x := Subtype.ext <| Option.some.inj <| (Option.some_get _).trans <|
    (PEquiv.mem_iff_mem α.toPEquiv).mpr (Option.mem_def.mpr (Option.some_get x.2).symm)
  right_inv y := Subtype.ext <| Option.some.inj <| (Option.some_get _).trans <|
    (PEquiv.mem_iff_mem α.toPEquiv).mp (Option.mem_def.mpr (Option.some_get y.2).symm)

lemma coe_domEquivRan_apply (α : PartialPerm X) (x : α.dom) :
    (domEquivRan α x : X) = (α.toPEquiv x.1).get x.2 := rfl

lemma coe_domEquivRan_symm_apply (α : PartialPerm X) (y : α.ran) :
    ((domEquivRan α).symm y : X) = (α.toPEquiv.symm y.1).get y.2 := rfl

@[simp, grind =] theorem toPEquiv_coe_dom (α : PartialPerm X) (x : α.dom) :
    α.toPEquiv x.1 = some (domEquivRan α x).1 := (Option.some_get x.2).symm

/-- For every $x \in \mathrm{dom}(\alpha)$, `(domEquivRan α x : X)` lies in `α.toPEquiv x`. -/
theorem coe_domEquivRan_mem_toPEquiv (α : PartialPerm X) (x : α.dom) :
    (domEquivRan α x : X) ∈ α.toPEquiv x.1 := Option.mem_def.mpr (toPEquiv_coe_dom α x)

/-- For every $y \in \mathrm{ran}(\alpha)$, `((domEquivRan α).symm y : X)` maps to $y$. -/
theorem mem_toPEquiv_domEquivRan_symm (α : PartialPerm X) (y : α.ran) :
    (y : X) ∈ α.toPEquiv (((domEquivRan α).symm y : α.dom) : X) :=
  (PEquiv.mem_iff_mem α.toPEquiv).mp (Option.mem_def.mpr (Option.some_get y.2).symm)

/-- The rank $\mathrm{rank}(\alpha) = \lvert \mathrm{dom}(\alpha) \rvert \in \mathbb{N}$ of a
partial bijection $\alpha \in \mathcal{I}(X)$ (via `Nat.card`). -/
@[expose] noncomputable def rank (α : PartialPerm X) : ℕ := Nat.card α.dom

lemma rank_def (α : PartialPerm X) : rank α = Nat.card α.dom := rfl

/-- The rank of a partial bijection equals the `Nat.card` of its range. -/
theorem rank_eq_natCard_ran (α : PartialPerm X) : rank α = Nat.card α.ran :=
  Nat.card_congr (domEquivRan α)

@[simp, grind =] theorem rank_star (α : PartialPerm X) : rank (star α) = rank α := by
  rw [rank_def, dom_star, ← rank_eq_natCard_ran]

@[simp, grind =] theorem rank_partialId (A : Set X) : rank (partialId A) = Nat.card A := by
  rw [rank_def, dom_partialId]

/-- Semigroup isomorphism $\mathcal{I}(X) \simeq_* \mathcal{I}(Y)$ induced by $e : X \simeq Y$ via
left-to-right conjugation $\alpha \mapsto e^{-1} \cdot \alpha \cdot e$. -/
@[expose] def equivCongr (e : X ≃ Y) : PartialPerm X ≃* PartialPerm Y where
  toFun f := ⟨e.symm.toPEquiv.trans (f.toPEquiv.trans e.toPEquiv)⟩
  invFun g := ⟨e.toPEquiv.trans (g.toPEquiv.trans e.symm.toPEquiv)⟩
  left_inv f := _root_.InverseSemigroup.PartialPerm.ext <| by
    simp only [← PEquiv.trans_assoc, ← Equiv.toPEquiv_trans, Equiv.self_trans_symm,
      Equiv.toPEquiv_refl, PEquiv.refl_trans]
    rw [PEquiv.trans_assoc, ← Equiv.toPEquiv_trans, Equiv.self_trans_symm,
      Equiv.toPEquiv_refl, PEquiv.trans_refl]
  right_inv g := _root_.InverseSemigroup.PartialPerm.ext <| by
    simp only [← PEquiv.trans_assoc, ← Equiv.toPEquiv_trans, Equiv.symm_trans_self,
      Equiv.toPEquiv_refl, PEquiv.refl_trans]
    rw [PEquiv.trans_assoc, ← Equiv.toPEquiv_trans, Equiv.symm_trans_self,
      Equiv.toPEquiv_refl, PEquiv.trans_refl]
  map_mul' f₁ f₂ := _root_.InverseSemigroup.PartialPerm.ext <| by
    calc e.symm.toPEquiv.trans ((f₁.toPEquiv.trans f₂.toPEquiv).trans e.toPEquiv)
        = e.symm.toPEquiv.trans (f₁.toPEquiv.trans ((e.toPEquiv.trans e.symm.toPEquiv).trans
            (f₂.toPEquiv.trans e.toPEquiv))) := by
          rw [← Equiv.toPEquiv_trans, Equiv.self_trans_symm, Equiv.toPEquiv_refl,
            PEquiv.refl_trans, PEquiv.trans_assoc]
      _ = (e.symm.toPEquiv.trans (f₁.toPEquiv.trans e.toPEquiv)).trans
          (e.symm.toPEquiv.trans (f₂.toPEquiv.trans e.toPEquiv)) := by
          simp only [PEquiv.trans_assoc]

lemma equivCongr_def (e : X ≃ Y) (f : PartialPerm X) :
    equivCongr e f = ⟨e.symm.toPEquiv.trans (f.toPEquiv.trans e.toPEquiv)⟩ := rfl

@[grind =] theorem mem_toPEquiv_equivCongr_iff (e : X ≃ Y) (f : PartialPerm X) {x y : Y} :
    y ∈ (equivCongr e f).toPEquiv x ↔ e.symm y ∈ f.toPEquiv (e.symm x) := by
  rw [equivCongr_def]
  change y ∈ (e.symm.toPEquiv.trans (f.toPEquiv.trans e.toPEquiv)) x ↔ _
  rw [PEquiv.mem_trans]
  refine ⟨?_, fun h ↦ ⟨e.symm x, Option.mem_def.mpr (Equiv.toPEquiv_apply e.symm x),
    (PEquiv.mem_trans _ _ _ _).mpr ⟨e.symm y, h, Option.mem_def.mpr
      ((Equiv.toPEquiv_apply e (e.symm y)).trans (congrArg some (e.apply_symm_apply y)))⟩⟩⟩
  rintro ⟨u, hu, hfu⟩
  obtain rfl : e.symm x = u :=
    Option.some.inj ((Equiv.toPEquiv_apply e.symm x).symm.trans (Option.mem_def.mp hu))
  rcases (PEquiv.mem_trans _ _ _ _).mp hfu with ⟨w, hw, hyw⟩
  obtain rfl : e w = y :=
    Option.some.inj ((Equiv.toPEquiv_apply e w).symm.trans (Option.mem_def.mp hyw))
  simpa only [e.symm_apply_apply] using hw

@[simp, grind =] theorem equivCongr_symm (e : X ≃ Y) :
    (equivCongr e).symm = equivCongr e.symm := rfl

@[simp, grind =] theorem dom_equivCongr (e : X ≃ Y) (f : PartialPerm X) :
    (equivCongr e f).dom = e '' f.dom := by
  ext y; simp only [mem_dom_iff, mem_toPEquiv_equivCongr_iff, Set.mem_image]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨e.symm y, ⟨e.symm z, hz⟩, e.apply_symm_apply y⟩, ?_⟩
  rintro ⟨x, ⟨w, hw⟩, rfl⟩; exact ⟨e w, by simpa only [e.symm_apply_apply] using hw⟩

@[simp, grind =] theorem rank_equivCongr (e : X ≃ Y) (f : PartialPerm X) :
    rank (equivCongr e f) = rank f := by
  rw [rank_def, rank_def, dom_equivCongr]
  exact Nat.card_congr (Equiv.Set.image e f.dom e.injective).symm

private lemma partialId_mul_of_dom_subset {A : Set X} {γ : PartialPerm X} (h : γ.dom ⊆ A) :
    partialId A * γ = γ := ext_mem_iff fun x y ↦ by
  simp only [toPEquiv_mul, PEquiv.mem_trans, mem_toPEquiv_partialId_iff]
  exact ⟨fun ⟨_, ⟨_, hxz⟩, hyz⟩ ↦ hxz ▸ hyz, fun hy ↦ ⟨x, ⟨h (mem_dom_iff.mpr ⟨y, hy⟩), rfl⟩, hy⟩⟩

private lemma mul_partialId_of_ran_subset {B : Set X} {γ : PartialPerm X} (h : γ.ran ⊆ B) :
    γ * partialId B = γ := ext_mem_iff fun x y ↦ by
  simp only [toPEquiv_mul, PEquiv.mem_trans, mem_toPEquiv_partialId_iff]
  exact ⟨fun ⟨_, hzx, _, hzy⟩ ↦ hzy ▸ hzx, fun hy ↦ ⟨y, hy, h (mem_ran_iff.mpr ⟨x, hy⟩), rfl⟩⟩

/-- An element $\gamma \in \mathcal{I}(X)$ belongs to $\alpha \mathcal{I}(X) \alpha$ iff
$\mathrm{dom}(\gamma) \subseteq \mathrm{dom}(\alpha)$ and
$\mathrm{ran}(\gamma) \subseteq \mathrm{ran}(\alpha)$. -/
theorem mem_localSubsemigroup_iff {α γ : PartialPerm X} :
    γ ∈ Semigroup.localSubsemigroup (PartialPerm X) α ↔ γ.dom ⊆ α.dom ∧ γ.ran ⊆ α.ran := by
  rw [Semigroup.mem_localSubsemigroup_iff]
  refine ⟨?_, fun ⟨hdom, hran⟩ ↦ ⟨star α * γ * star α, ?_⟩⟩
  · rintro ⟨u, rfl⟩
    exact ⟨by rw [mul_assoc]; exact dom_mul_subset α (u * α), ran_mul_subset (α * u) α⟩
  · calc α * (star α * γ * star α) * α = (α * star α) * γ * (star α * α) := by simp only [mul_assoc]
      _ = partialId α.dom * γ * partialId α.ran := by
        rw [mul_star_self_eq_partialId_dom, star_mul_self_eq_partialId_ran]
      _ = γ := by rw [partialId_mul_of_dom_subset hdom, mul_partialId_of_ran_subset hran]

private noncomputable def restrictPEquiv {A : Set X}
    (γ : Semigroup.localSubsemigroup (PartialPerm X) (partialId A)) : A ≃. A := by
  classical
  have hdom : γ.1.dom ⊆ A := by
    simpa only [dom_partialId] using (mem_localSubsemigroup_iff.mp γ.2).1
  have hran : γ.1.ran ⊆ A := by
    simpa only [ran_partialId] using (mem_localSubsemigroup_iff.mp γ.2).2
  exact
    { toFun := fun a ↦ if ha : (γ.1.toPEquiv a.1).isSome then
        some ⟨(γ.1.toPEquiv a.1).get ha,
          hran (mem_ran_iff.mpr ⟨a.1, Option.mem_def.mpr (Option.some_get ha).symm⟩)⟩ else none
      invFun := fun b ↦ if hb : (γ.1.toPEquiv.symm b.1).isSome then
        some ⟨(γ.1.toPEquiv.symm b.1).get hb, hdom (mem_dom_iff.mpr ⟨b.1,
          (PEquiv.mem_iff_mem γ.1.toPEquiv).mp (Option.mem_def.mpr (Option.some_get hb).symm)⟩)⟩
        else none
      inv := fun a b ↦ by
        by_cases ha : (γ.1.toPEquiv a.1).isSome <;> by_cases hb : (γ.1.toPEquiv.symm b.1).isSome <;>
          simp only [ha, hb, ↓reduceDIte, Option.some.injEq]
        · refine ⟨fun hEq ↦ Subtype.ext ?_, fun hEq ↦ Subtype.ext ?_⟩
          · have hx : (γ.1.toPEquiv.symm b.1).get hb = a.1 := congrArg Subtype.val hEq
            exact Option.some.inj ((Option.some_get ha).trans ((PEquiv.mem_iff_mem γ.1.toPEquiv).mp
              (hx ▸ Option.mem_def.mpr (Option.some_get hb).symm)))
          · have hy : (γ.1.toPEquiv a.1).get ha = b.1 := congrArg Subtype.val hEq
            exact Option.some.inj ((Option.some_get hb).trans ((PEquiv.mem_iff_mem γ.1.toPEquiv).mpr
              (hy ▸ Option.mem_def.mpr (Option.some_get ha).symm)))
        · refine ⟨(fun h ↦ nomatch h), fun hEq ↦ ?_⟩
          have hy : (γ.1.toPEquiv a.1).get ha = b.1 := congrArg Subtype.val hEq
          exact (hb (Option.isSome_iff_exists.mpr ⟨a.1, (PEquiv.mem_iff_mem γ.1.toPEquiv).mpr
            (hy ▸ Option.mem_def.mpr (Option.some_get ha).symm)⟩)).elim
        · refine ⟨fun hEq ↦ ?_, (fun h ↦ nomatch h)⟩
          have hx : (γ.1.toPEquiv.symm b.1).get hb = a.1 := congrArg Subtype.val hEq
          exact (ha (Option.isSome_iff_exists.mpr ⟨b.1, (PEquiv.mem_iff_mem γ.1.toPEquiv).mp
            (hx ▸ Option.mem_def.mpr (Option.some_get hb).symm)⟩)).elim
        · simp }

private lemma mem_restrictPEquiv_iff {A : Set X}
    (γ : Semigroup.localSubsemigroup (PartialPerm X) (partialId A)) {a b : A} :
    b ∈ restrictPEquiv γ a ↔ b.1 ∈ γ.1.toPEquiv a.1 := by
  classical
  change b ∈ (if ha : (γ.1.toPEquiv a.1).isSome then some _ else none) ↔ _
  split_ifs with ha
  · rw [Option.mem_def, Option.some.injEq, Option.mem_def]
    exact ⟨fun hEq ↦ (congrArg Subtype.val hEq) ▸ (Option.some_get ha).symm,
      fun hb ↦ Subtype.ext (Option.some.inj ((Option.some_get ha).trans hb))⟩
  · exact ⟨(fun h ↦ nomatch Option.mem_def.mp h),
      fun hb ↦ (ha (Option.isSome_iff_exists.mpr ⟨b.1, hb⟩)).elim⟩

private noncomputable def extendPEquiv (A : Set X) (δ : PartialPerm A) : X ≃. X := by
  classical
  exact
    { toFun := fun x ↦ if hx : x ∈ A then (δ.toPEquiv ⟨x, hx⟩).map Subtype.val else none
      invFun := fun y ↦ if hy : y ∈ A then (δ.toPEquiv.symm ⟨y, hy⟩).map Subtype.val else none
      inv := fun x y ↦ by
        by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
          simp only [hx, hy, ↓reduceDIte, Option.map_eq_some_iff]
        · refine ⟨?_, ?_⟩
          · rintro ⟨a, ha, rfl⟩
            exact ⟨⟨y, hy⟩, (PEquiv.mem_iff_mem δ.toPEquiv).mp (Option.mem_def.mpr ha), rfl⟩
          · rintro ⟨b, hb, rfl⟩
            exact ⟨⟨x, hx⟩, (PEquiv.mem_iff_mem δ.toPEquiv).mpr (Option.mem_def.mpr hb), rfl⟩
        · exact ⟨(fun h ↦ nomatch h), fun ⟨b, _, hEq⟩ ↦ (hy (hEq ▸ b.2)).elim⟩
        · exact ⟨fun ⟨a, _, hEq⟩ ↦ (hx (hEq ▸ a.2)).elim, (fun h ↦ nomatch h)⟩
        · simp }

private lemma mem_extendPEquiv_iff {A : Set X} {δ : PartialPerm A} {x y : X} :
    y ∈ extendPEquiv A δ x ↔ ∃ (hx : x ∈ A) (hy : y ∈ A), ⟨y, hy⟩ ∈ δ.toPEquiv ⟨x, hx⟩ := by
  classical
  change y ∈ (if hx : x ∈ A then (δ.toPEquiv ⟨x, hx⟩).map Subtype.val else none) ↔ _
  split_ifs with hx
  · rw [Option.mem_def, Option.map_eq_some_iff]
    exact ⟨fun ⟨b, hb, hEq⟩ ↦ ⟨hx, hEq ▸ b.2, by subst hEq; exact Option.mem_def.mpr hb⟩,
      fun ⟨_, hy, hm⟩ ↦ ⟨⟨y, hy⟩, Option.mem_def.mp hm, rfl⟩⟩
  · exact ⟨(fun h ↦ nomatch Option.mem_def.mp h), fun ⟨hx', _, _⟩ ↦ (hx hx').elim⟩

private lemma extendPEquiv_mem_localSubsemigroup (A : Set X) (δ : PartialPerm A) :
    (⟨extendPEquiv A δ⟩ : PartialPerm X) ∈
      Semigroup.localSubsemigroup (PartialPerm X) (partialId A) :=
  mem_localSubsemigroup_iff.mpr ⟨fun x hx ↦ by
    rcases mem_dom_iff.mp hx with ⟨y, hy⟩; rcases mem_extendPEquiv_iff.mp hy with ⟨hxA, _, _⟩
    simpa only [dom_partialId] using hxA, fun y hy ↦ by
    rcases mem_ran_iff.mp hy with ⟨x, hx⟩; rcases mem_extendPEquiv_iff.mp hx with ⟨_, hyA, _⟩
    simpa only [ran_partialId] using hyA⟩

/-- Partial-identity compression isomorphism
$\mathrm{Res}_A : \mathrm{id}_A \mathcal{I}(X) \mathrm{id}_A \simeq_* \mathcal{I}(A)$ restricting
domains and ranges to $A \subseteq X$, with inverse extending by `none` outside $A$. -/
noncomputable def localSubsemigroupPartialIdMulEquiv (A : Set X) :
    Semigroup.localSubsemigroup (PartialPerm X) (partialId A) ≃* PartialPerm A where
  toFun γ := ⟨restrictPEquiv γ⟩
  invFun δ := ⟨⟨extendPEquiv A δ⟩, extendPEquiv_mem_localSubsemigroup A δ⟩
  left_inv γ := Subtype.ext <| ext_mem_iff fun x y ↦ by
    have hγ := mem_localSubsemigroup_iff.mp γ.2
    rw [dom_partialId, ran_partialId] at hγ
    change y ∈ extendPEquiv A ⟨restrictPEquiv γ⟩ x ↔ y ∈ γ.1.toPEquiv x
    rw [mem_extendPEquiv_iff]
    exact ⟨fun ⟨hx, hy, hm⟩ ↦ (mem_restrictPEquiv_iff γ (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)).mp hm,
      fun hy ↦ ⟨hγ.1 (mem_dom_iff.mpr ⟨y, hy⟩), hγ.2 (mem_ran_iff.mpr ⟨x, hy⟩),
        (mem_restrictPEquiv_iff γ).mpr hy⟩⟩
  right_inv δ := ext_mem_iff fun a b ↦ by
    change b ∈ restrictPEquiv ⟨⟨extendPEquiv A δ⟩, extendPEquiv_mem_localSubsemigroup A δ⟩ a ↔
      b ∈ δ.toPEquiv a
    rw [mem_restrictPEquiv_iff]
    change b.1 ∈ extendPEquiv A δ a.1 ↔ b ∈ δ.toPEquiv a
    rw [mem_extendPEquiv_iff]
    exact ⟨fun ⟨_, _, hm⟩ ↦ hm, fun hb ↦ ⟨a.2, b.2, hb⟩⟩
  map_mul' γ₁ γ₂ := ext_mem_iff fun a c ↦ by
    have hγ₁ := mem_localSubsemigroup_iff.mp γ₁.2
    rw [dom_partialId, ran_partialId] at hγ₁
    simp only [toPEquiv_mul, PEquiv.mem_trans]
    change c ∈ restrictPEquiv (γ₁ * γ₂) a ↔
      ∃ b : A, b ∈ restrictPEquiv γ₁ a ∧ c ∈ restrictPEquiv γ₂ b
    simp only [mem_restrictPEquiv_iff]
    exact ⟨fun hz ↦ let ⟨y, hy₁, hy₂⟩ := (PEquiv.mem_trans _ _ _ _).mp hz
        ⟨⟨y, hγ₁.2 (mem_ran_iff.mpr ⟨a.1, hy₁⟩)⟩, hy₁, hy₂⟩,
      fun ⟨b, hy₁, hz₂⟩ ↦ (PEquiv.mem_trans _ _ _ _).mpr ⟨b.1, hy₁, hz₂⟩⟩

@[grind =] theorem mem_toPEquiv_localSubsemigroupPartialIdMulEquiv_iff (A : Set X)
    (γ : Semigroup.localSubsemigroup (PartialPerm X) (partialId A)) {a b : A} :
    b ∈ (localSubsemigroupPartialIdMulEquiv A γ).toPEquiv a ↔ b.1 ∈ γ.1.toPEquiv a.1 :=
  mem_restrictPEquiv_iff γ

@[grind =] theorem mem_toPEquiv_localSubsemigroupPartialIdMulEquiv_symm_iff (A : Set X)
    (δ : PartialPerm A) {x y : X} :
    y ∈ ((localSubsemigroupPartialIdMulEquiv A).symm δ : PartialPerm X).toPEquiv x ↔
      ∃ (hx : x ∈ A) (hy : y ∈ A), ⟨y, hy⟩ ∈ δ.toPEquiv ⟨x, hx⟩ :=
  mem_extendPEquiv_iff

@[simp, grind =] theorem rank_localSubsemigroupPartialIdMulEquiv (A : Set X)
    (γ : Semigroup.localSubsemigroup (PartialPerm X) (partialId A)) :
    rank (localSubsemigroupPartialIdMulEquiv A γ) = rank γ.1 := by
  have hγ := mem_localSubsemigroup_iff.mp γ.2
  rw [dom_partialId, ran_partialId] at hγ; rw [rank_def, rank_def]
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨x.1.1, let ⟨b, hb⟩ := mem_dom_iff.mp x.2
        mem_dom_iff.mpr ⟨b.1, (mem_toPEquiv_localSubsemigroupPartialIdMulEquiv_iff A γ).mp hb⟩⟩
      invFun := fun x ↦ ⟨⟨x.1, hγ.1 x.2⟩, let ⟨y, hy⟩ := mem_dom_iff.mp x.2
        mem_dom_iff.mpr ⟨⟨y, hγ.2 (mem_ran_iff.mpr ⟨x.1, hy⟩)⟩,
          (mem_toPEquiv_localSubsemigroupPartialIdMulEquiv_iff A γ).mpr hy⟩⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }

end RankAndCompression
end InverseSemigroup.PartialPerm

/-! ### 2. Bridge, Empty Partial Bijection, Idempotents, and Rank on `SymmetricInverseMonoid` -/

namespace SymmetricInverseMonoid

open _root_.InverseSemigroup (PartialPerm)

section BridgeBotIdempotentsAndRank
variable {n : ℕ}

private lemma eq_of_subset_of_natCard_le {X : Type*} [Finite X] {S T : Set X}
    (hST : S ⊆ T) (hcard : Nat.card T ≤ Nat.card S) : S = T := by
  classical
  cases nonempty_fintype X
  refine Set.Subset.antisymm hST fun x hxT ↦ ?_
  by_contra hxS
  have hlt : Fintype.card S < Fintype.card T :=
    Fintype.card_lt_of_injective_of_notMem (Set.inclusion hST) (Set.inclusion_injective hST)
      (b := ⟨x, hxT⟩) (by
        rintro ⟨⟨y, hyS⟩, h⟩
        have hyx : y = x := congrArg Subtype.val h
        exact hxS (hyx ▸ hyS))
  simp only [Nat.card_eq_fintype_card] at hcard; omega

private noncomputable def ofDomEmb {r : ℕ} (S : Set (Fin r)) (g : S ↪ Fin r) :
    SymmetricInverseMonoid r := by
  classical
  exact ⟨{ toFun := fun a ↦ if ha : a ∈ S then some (g ⟨a, ha⟩) else none
           invFun := fun b ↦ if hb : ∃ a : S, g a = b then some hb.choose.1 else none
           inv := fun a b ↦ by
             by_cases ha : a ∈ S
             · simp only [ha, ↓reduceDIte, Option.some.injEq]
               refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
               · split_ifs at h with hb
                 exact (Subtype.ext (Option.some.inj h) : hb.choose = ⟨a, ha⟩) ▸ hb.choose_spec
               · have hb : ∃ a' : S, g a' = b := ⟨⟨a, ha⟩, h⟩
                 simp only [hb, ↓reduceDIte, Option.some.injEq]
                 exact congrArg Subtype.val (g.injective (hb.choose_spec.trans h.symm))
             · simp only [ha, ↓reduceDIte, reduceCtorEq, iff_false]
               split_ifs with hb
               · simp only [Option.some.injEq]; rintro rfl; exact ha hb.choose.2
               · simp }⟩

private lemma mem_toPEquiv_ofDomEmb_iff {r : ℕ} {S : Set (Fin r)} {g : S ↪ Fin r} {a b : Fin r} :
    b ∈ (ofDomEmb S g).toPEquiv a ↔ ∃ ha : a ∈ S, g ⟨a, ha⟩ = b := by
  classical
  change b ∈ (if ha : a ∈ S then some (g ⟨a, ha⟩) else none) ↔ _
  by_cases ha : a ∈ S <;> simp [ha, Option.mem_def, eq_comm]

private lemma dom_ofDomEmb {r : ℕ} (S : Set (Fin r)) (g : S ↪ Fin r) :
    (ofDomEmb S g).dom = S := by
  ext a; simp only [mem_dom_iff, mem_toPEquiv_ofDomEmb_iff]
  exact ⟨fun ⟨_, ha, _⟩ ↦ ha, fun ha ↦ ⟨g ⟨a, ha⟩, ha, rfl⟩⟩

/-- Canonical multiplicative isomorphism $\mathcal{I}_n \simeq_* \mathcal{I}(\mathrm{Fin}\,n)$
identifying `SymmetricInverseMonoid n` with `InverseSemigroup.PartialPerm (Fin n)`. -/
@[expose] def mulEquivPartialPerm (n : ℕ) :
    SymmetricInverseMonoid n ≃* PartialPerm (Fin n) where
  toFun α := ⟨α.toPEquiv⟩
  invFun f := ⟨f.toPEquiv⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

lemma mulEquivPartialPerm_def (n : ℕ) (α : SymmetricInverseMonoid n) :
    mulEquivPartialPerm n α = ⟨α.toPEquiv⟩ := rfl

lemma mulEquivPartialPerm_symm_def (n : ℕ) (f : PartialPerm (Fin n)) :
    (mulEquivPartialPerm n).symm f = ⟨f.toPEquiv⟩ := rfl

theorem mulEquivPartialPerm_apply (α : SymmetricInverseMonoid n) :
    mulEquivPartialPerm n α = ⟨α.toPEquiv⟩ := rfl

theorem mulEquivPartialPerm_symm_apply (f : PartialPerm (Fin n)) :
    (mulEquivPartialPerm n).symm f = ⟨f.toPEquiv⟩ := rfl

@[simp, grind =] theorem toPEquiv_mulEquivPartialPerm_apply (α : SymmetricInverseMonoid n) :
    (mulEquivPartialPerm n α).toPEquiv = α.toPEquiv := rfl

@[simp, grind =] theorem toPEquiv_mulEquivPartialPerm_symm_apply (f : PartialPerm (Fin n)) :
    ((mulEquivPartialPerm n).symm f).toPEquiv = f.toPEquiv := rfl

@[simp, grind =] theorem mulEquivPartialPerm_star (α : SymmetricInverseMonoid n) :
    mulEquivPartialPerm n (star α) = star (mulEquivPartialPerm n α) := rfl

@[simp, grind =] theorem mulEquivPartialPerm_symm_star (f : PartialPerm (Fin n)) :
    (mulEquivPartialPerm n).symm (star f) = star ((mulEquivPartialPerm n).symm f) := rfl

@[simp, grind =] theorem dom_mulEquivPartialPerm (α : SymmetricInverseMonoid n) :
    (mulEquivPartialPerm n α).dom = α.dom := rfl

@[simp, grind =] theorem dom_mulEquivPartialPerm_symm (f : PartialPerm (Fin n)) :
    ((mulEquivPartialPerm n).symm f).dom = f.dom := rfl

@[simp, grind =] theorem ran_mulEquivPartialPerm (α : SymmetricInverseMonoid n) :
    (mulEquivPartialPerm n α).ran = α.ran := rfl

@[simp, grind =] theorem ran_mulEquivPartialPerm_symm (f : PartialPerm (Fin n)) :
    ((mulEquivPartialPerm n).symm f).ran = f.ran := rfl

@[simp, grind =] theorem mulEquivPartialPerm_partialId (A : Set (Fin n)) :
    mulEquivPartialPerm n (partialId A) = _root_.InverseSemigroup.PartialPerm.partialId A := rfl

@[simp, grind =] theorem mulEquivPartialPerm_symm_partialId (A : Set (Fin n)) :
    (mulEquivPartialPerm n).symm (_root_.InverseSemigroup.PartialPerm.partialId A) =
      partialId A := rfl

/-- Empty partial bijection $\bot \in \mathcal{I}_n$ with empty domain and range. -/
instance instBot : Bot (SymmetricInverseMonoid n) := ⟨⟨⊥⟩⟩

lemma bot_def : (⊥ : SymmetricInverseMonoid n) = ⟨⊥⟩ := rfl

@[simp, grind =] theorem toPEquiv_bot : (⊥ : SymmetricInverseMonoid n).toPEquiv = ⊥ := rfl

@[simp, grind =] theorem dom_bot : (⊥ : SymmetricInverseMonoid n).dom = ∅ :=
  Set.eq_empty_of_forall_notMem fun x hx ↦
    let ⟨_, hy⟩ := mem_dom_iff.mp hx; nomatch (PEquiv.bot_apply x).symm.trans (Option.mem_def.mp hy)

@[simp, grind =] theorem ran_bot : (⊥ : SymmetricInverseMonoid n).ran = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hy ↦
    let ⟨x, hx⟩ := mem_ran_iff.mp hy; nomatch (PEquiv.bot_apply x).symm.trans (Option.mem_def.mp hx)

@[simp, grind =] theorem bot_mul (α : SymmetricInverseMonoid n) : ⊥ * α = ⊥ :=
  SymmetricInverseMonoid.ext (PEquiv.bot_trans α.toPEquiv)

@[simp, grind =] theorem mul_bot (α : SymmetricInverseMonoid n) : α * ⊥ = ⊥ :=
  SymmetricInverseMonoid.ext (PEquiv.trans_bot α.toPEquiv)

@[simp, grind =] theorem star_bot : star (⊥ : SymmetricInverseMonoid n) = ⊥ :=
  SymmetricInverseMonoid.ext PEquiv.symm_bot

@[simp, grind =] theorem partialId_empty : partialId (∅ : Set (Fin n)) = ⊥ :=
  ext_mem_iff fun x _ ↦ by
    rw [mem_toPEquiv_partialId_iff]
    exact ⟨fun ⟨hx, _⟩ ↦ hx.elim,
      fun hy ↦ nomatch (PEquiv.bot_apply x).symm.trans (Option.mem_def.mp hy)⟩

/-- The partial identity map `A ↦ partialId A` on $\mathcal{I}_n$ is injective. -/
theorem partialId_injective : Function.Injective (@partialId n) := fun A B h ↦ by
  rw [← dom_partialId A, ← dom_partialId B, h]

@[simp, grind =] theorem partialId_inj {A B : Set (Fin n)} : partialId A = partialId B ↔ A = B :=
  partialId_injective.eq_iff

/-- Every partial identity $\mathrm{id}_A \in \mathcal{I}_n$ satisfies `IsIdempotentElem`. -/
theorem isIdempotentElem_partialId (A : Set (Fin n)) : IsIdempotentElem (partialId A) := by
  rw [IsIdempotentElem, partialId_mul_partialId, Set.inter_self]

/-- An element $e \in \mathcal{I}_n$ is idempotent iff $e = \mathrm{id}_A$ for some $A$. -/
theorem isIdempotentElem_iff_exists_partialId {e : SymmetricInverseMonoid n} :
    IsIdempotentElem e ↔ ∃ A : Set (Fin n), e = partialId A := by
  refine ⟨fun he ↦ ⟨e.dom, ?_⟩, fun ⟨A, hA⟩ ↦ hA ▸ isIdempotentElem_partialId A⟩
  have hstar : star e = e := _root_.InverseSemigroup.star_eq_self_of_mem_idempotents
    (_root_.InverseSemigroup.mem_idempotents_iff_isIdempotentElem.mpr he)
  calc e = e * e := he.eq.symm
    _ = e * star e := by rw [hstar]
    _ = partialId e.dom := mul_star_self_eq_partialId_dom e

/-- The set of idempotents $E(\mathcal{I}_n)$ equals `Set.range partialId`. -/
theorem idempotents_eq_range_partialId (n : ℕ) :
    _root_.InverseSemigroup.idempotents (SymmetricInverseMonoid n) = Set.range (@partialId n) := by
  ext e
  rw [_root_.InverseSemigroup.mem_idempotents_iff_isIdempotentElem,
    isIdempotentElem_iff_exists_partialId, Set.mem_range]
  exact exists_congr fun _ ↦ eq_comm

/-- Canonical bijection $\mathrm{dom}(\alpha) \simeq \mathrm{ran}(\alpha)$ for $\alpha \in
\mathcal{I}_n$. -/
@[expose] def domEquivRan (α : SymmetricInverseMonoid n) : α.dom ≃ α.ran :=
  InverseSemigroup.PartialPerm.domEquivRan (mulEquivPartialPerm n α)

lemma domEquivRan_def (α : SymmetricInverseMonoid n) :
    domEquivRan α = InverseSemigroup.PartialPerm.domEquivRan (mulEquivPartialPerm n α) := rfl

@[simp, grind =] theorem toPEquiv_coe_dom (α : SymmetricInverseMonoid n) (x : α.dom) :
    α.toPEquiv x.1 = some (domEquivRan α x).1 := (Option.some_get x.2).symm

/-- For $x \in \mathrm{dom}(\alpha)$, `(domEquivRan α x : Fin n)` lies in `α.toPEquiv x`. -/
theorem coe_domEquivRan_mem_toPEquiv (α : SymmetricInverseMonoid n) (x : α.dom) :
    (domEquivRan α x : Fin n) ∈ α.toPEquiv x.1 := Option.mem_def.mpr (toPEquiv_coe_dom α x)

/-- The rank $\mathrm{rank}(\alpha) = \lvert \mathrm{dom}(\alpha) \rvert \in \mathbb{N}$ of a
partial bijection $\alpha \in \mathcal{I}_n$. -/
@[expose] noncomputable def rank (α : SymmetricInverseMonoid n) : ℕ := Nat.card α.dom

lemma rank_def (α : SymmetricInverseMonoid n) : rank α = Nat.card α.dom := rfl

/-- The rank of $\alpha \in \mathcal{I}_n$ agrees with `PartialPerm.rank` via
`mulEquivPartialPerm`. -/
theorem rank_eq_partialPerm_rank (α : SymmetricInverseMonoid n) :
    rank α = InverseSemigroup.PartialPerm.rank (mulEquivPartialPerm n α) := rfl

/-- The rank of $\alpha \in \mathcal{I}_n$ equals `Nat.card α.ran`. -/
theorem rank_eq_natCard_ran (α : SymmetricInverseMonoid n) : rank α = Nat.card α.ran :=
  Nat.card_congr (domEquivRan α)

@[simp, grind =] theorem rank_bot : rank (⊥ : SymmetricInverseMonoid n) = 0 := by
  rw [rank_def, dom_bot, Nat.card_eq_fintype_card, Fintype.card_eq_zero]

@[simp, grind =] theorem rank_one : rank (1 : SymmetricInverseMonoid n) = n := by
  rw [rank_def, dom_one]
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
    Nat.card_congr (Equiv.Set.univ (Fin n))

@[simp, grind =] theorem rank_star (α : SymmetricInverseMonoid n) : rank (star α) = rank α := by
  rw [rank_def, dom_star, ← rank_eq_natCard_ran]

@[simp, grind =] theorem rank_ofPerm (σ : Equiv.Perm (Fin n)) : rank (ofPerm σ) = n := by
  rw [rank_def, dom_ofPerm]
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
    Nat.card_congr (Equiv.Set.univ (Fin n))

@[simp, grind =] theorem rank_partialId (A : Set (Fin n)) : rank (partialId A) = Nat.card A := by
  rw [rank_def, dom_partialId]

/-- Every element $\alpha \in \mathcal{I}_n$ satisfies $\mathrm{rank}(\alpha) \le n$. -/
theorem rank_le (α : SymmetricInverseMonoid n) : rank α ≤ n := by
  have hle : Nat.card α.dom ≤ Nat.card (Fin n) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective
  simpa only [rank_def, Nat.card_eq_fintype_card, Fintype.card_fin] using hle

/-- Left submultiplicativity of rank: $\mathrm{rank}(\alpha \beta) \le \mathrm{rank}(\alpha)$. -/
theorem rank_mul_le_left (α β : SymmetricInverseMonoid n) : rank (α * β) ≤ rank α :=
  Nat.card_le_card_of_injective (Set.inclusion (α.dom_mul_subset β))
    (Set.inclusion_injective (α.dom_mul_subset β))

/-- Right submultiplicativity of rank: $\mathrm{rank}(\alpha \beta) \le \mathrm{rank}(\beta)$. -/
theorem rank_mul_le_right (α β : SymmetricInverseMonoid n) : rank (α * β) ≤ rank β := by
  rw [rank_eq_natCard_ran, rank_eq_natCard_ran]
  exact Nat.card_le_card_of_injective (Set.inclusion (α.ran_mul_subset β))
    (Set.inclusion_injective (α.ran_mul_subset β))

/-- The squared rank $\mathrm{rank}(\alpha^2)$ equals
$\lvert \mathrm{dom}(\alpha) \cap \mathrm{ran}(\alpha) \rvert$. -/
theorem rank_sq_eq_natCard_dom_inter_ran (α : SymmetricInverseMonoid n) :
    rank (α ^ 2) = Nat.card (α.dom ∩ α.ran : Set (Fin n)) := by
  rw [sq, rank_def]
  refine Nat.card_congr
    { toFun := fun x ↦
        have hx : x.1 ∈ α.dom := α.dom_mul_subset α x.2
        ⟨(domEquivRan α ⟨x.1, hx⟩).1, ⟨by
          rcases mem_dom_iff.mp x.2 with ⟨z, hz⟩
          rcases mem_toPEquiv_mul_iff.mp hz with ⟨y, hyx, hyz⟩
          have hyEq : (domEquivRan α ⟨x.1, hx⟩).1 = y :=
            Option.some.inj ((toPEquiv_coe_dom α ⟨x.1, hx⟩).symm.trans (Option.mem_def.mp hyx))
          exact hyEq ▸ mem_dom_iff.mpr ⟨z, hyz⟩, (domEquivRan α ⟨x.1, hx⟩).2⟩⟩
      invFun := fun y ↦ ⟨((domEquivRan α).symm ⟨y.1, y.2.2⟩).1, by
        rcases mem_dom_iff.mp y.2.1 with ⟨z, hz⟩
        exact mem_dom_iff.mpr ⟨z, mem_toPEquiv_mul_iff.mpr ⟨y.1,
          InverseSemigroup.PartialPerm.mem_toPEquiv_domEquivRan_symm (mulEquivPartialPerm n α)
            ⟨y.1, y.2.2⟩, hz⟩⟩⟩
      left_inv := fun x ↦ Subtype.ext <| by
        dsimp only
        exact congrArg Subtype.val
          ((domEquivRan α).symm_apply_apply ⟨x.1, α.dom_mul_subset α x.2⟩)
      right_inv := fun y ↦ Subtype.ext <| by
        dsimp only
        exact congrArg Subtype.val ((domEquivRan α).apply_symm_apply ⟨y.1, y.2.2⟩) }

/-- An element $\alpha \in \mathcal{I}_n$ is a unit iff $\mathrm{rank}(\alpha) = n$. -/
theorem isUnit_iff_rank_eq {α : SymmetricInverseMonoid n} : IsUnit α ↔ rank α = n := by
  rw [isUnit_iff_dom_eq_univ]
  have huniv : Nat.card (Set.univ : Set (Fin n)) = n := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
      Nat.card_congr (Equiv.Set.univ (Fin n))
  exact ⟨fun h ↦ by rw [rank_def, h, huniv],
    fun h ↦ eq_of_subset_of_natCard_le (Set.subset_univ α.dom) (by rw [huniv, ← rank_def, h])⟩

/-- If $\mathrm{rank}(\alpha) = n$, then $\alpha \mathcal{I}_n \alpha = \top$. -/
theorem localSubsemigroup_eq_top_of_rank_eq {α : SymmetricInverseMonoid n} (h : rank α = n) :
    Semigroup.localSubsemigroup (SymmetricInverseMonoid n) α = ⊤ :=
  PaperLib.IsUnit.localSubsemigroup_eq_top (isUnit_iff_rank_eq.mpr h)

/-- If $\mathrm{rank}(\alpha) = n$, then $\alpha \mathcal{I}_n \alpha \simeq_* \mathcal{I}_n$. -/
theorem nonempty_localSubsemigroup_mulEquiv_self {α : SymmetricInverseMonoid n} (h : rank α = n) :
    Nonempty (Semigroup.localSubsemigroup (SymmetricInverseMonoid n) α ≃*
      SymmetricInverseMonoid n) :=
  PaperLib.IsUnit.nonempty_localSubsemigroup_mulEquiv (isUnit_iff_rank_eq.mpr h)

/-- An element $\gamma \in \mathcal{I}_n$ belongs to $\alpha \mathcal{I}_n \alpha$ iff
$\mathrm{dom}(\gamma) \subseteq \mathrm{dom}(\alpha)$ and
$\mathrm{ran}(\gamma) \subseteq \mathrm{ran}(\alpha)$. -/
theorem mem_localSubsemigroup_iff {α γ : SymmetricInverseMonoid n} :
    γ ∈ Semigroup.localSubsemigroup (SymmetricInverseMonoid n) α ↔
      γ.dom ⊆ α.dom ∧ γ.ran ⊆ α.ran := by
  have h1 : γ ∈ Semigroup.localSubsemigroup (SymmetricInverseMonoid n) α ↔
      mulEquivPartialPerm n γ ∈
        Semigroup.localSubsemigroup (PartialPerm (Fin n))
          (mulEquivPartialPerm n α) := by
    simp only [Semigroup.mem_localSubsemigroup_iff]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨mulEquivPartialPerm n u, by rw [← map_mul, ← map_mul, hu]⟩,
      fun ⟨v, hv⟩ ↦ ⟨(mulEquivPartialPerm n).symm v, (mulEquivPartialPerm n).injective <| by
        simp only [map_mul, _root_.MulEquiv.apply_symm_apply, hv]⟩⟩
  rw [h1, InverseSemigroup.PartialPerm.mem_localSubsemigroup_iff, dom_mulEquivPartialPerm,
    dom_mulEquivPartialPerm, ran_mulEquivPartialPerm, ran_mulEquivPartialPerm]

end BridgeBotIdempotentsAndRank

/-! ### 3. Combinatorial Cardinality of `SymmetricInverseMonoid` -/

section CombinatorialCardinality

private def domRanFinset {m : ℕ} (α : SymmetricInverseMonoid m) :
    Finset (Fin m) × Finset (Fin m) :=
  (Finset.univ.filter (fun x ↦ (α.toPEquiv x).isSome),
    Finset.univ.filter (fun y ↦ (α.toPEquiv.symm y).isSome))

private lemma mem_fst_of_domRanFinset {m : ℕ} {α : SymmetricInverseMonoid m}
    {A B : Finset (Fin m)} (h : domRanFinset α = (A, B)) {x : Fin m} :
    x ∈ A ↔ (α.toPEquiv x).isSome := by
  have hA : Finset.univ.filter (fun z : Fin m ↦ (α.toPEquiv z).isSome) = A := congrArg Prod.fst h
  rw [← hA, Finset.mem_filter]; simp

private lemma mem_snd_of_domRanFinset {m : ℕ} {α : SymmetricInverseMonoid m}
    {A B : Finset (Fin m)} (h : domRanFinset α = (A, B)) {y : Fin m} :
    y ∈ B ↔ (α.toPEquiv.symm y).isSome := by
  have hB : Finset.univ.filter (fun z : Fin m ↦ (α.toPEquiv.symm z).isSome) = B :=
    congrArg Prod.snd h
  rw [← hB, Finset.mem_filter]; simp

private def fiberEquiv {m : ℕ} (A B : Finset (Fin m)) :
    {α : SymmetricInverseMonoid m // domRanFinset α = (A, B)} ≃ (A ≃ B) where
  toFun α :=
    { toFun := fun x ↦
        have hx : (α.1.toPEquiv x.1).isSome := (mem_fst_of_domRanFinset α.2).mp x.2
        ⟨(α.1.toPEquiv x.1).get hx, (mem_snd_of_domRanFinset α.2).mpr
          (Option.isSome_iff_exists.mpr ⟨x.1, (PEquiv.mem_iff_mem α.1.toPEquiv).mpr
            (Option.mem_def.mpr (Option.some_get hx).symm)⟩)⟩
      invFun := fun y ↦
        have hy : (α.1.toPEquiv.symm y.1).isSome := (mem_snd_of_domRanFinset α.2).mp y.2
        ⟨(α.1.toPEquiv.symm y.1).get hy, (mem_fst_of_domRanFinset α.2).mpr
          (Option.isSome_iff_exists.mpr ⟨y.1, (PEquiv.mem_iff_mem α.1.toPEquiv).mp
            (Option.mem_def.mpr (Option.some_get hy).symm)⟩)⟩
      left_inv := fun x ↦ Subtype.ext <| by
        dsimp only
        have hx : (α.1.toPEquiv x.1).isSome := (mem_fst_of_domRanFinset α.2).mp x.2
        exact Option.some.inj ((Option.some_get _).trans ((PEquiv.mem_iff_mem α.1.toPEquiv).mpr
          (Option.mem_def.mpr (Option.some_get hx).symm)))
      right_inv := fun y ↦ Subtype.ext <| by
        dsimp only
        have hy : (α.1.toPEquiv.symm y.1).isSome := (mem_snd_of_domRanFinset α.2).mp y.2
        exact Option.some.inj ((Option.some_get _).trans ((PEquiv.mem_iff_mem α.1.toPEquiv).mp
          (Option.mem_def.mpr (Option.some_get hy).symm))) }
  invFun e :=
    ⟨⟨{ toFun := fun x ↦ if hx : x ∈ A then some (e ⟨x, hx⟩).1 else none
        invFun := fun y ↦ if hy : y ∈ B then some (e.symm ⟨y, hy⟩).1 else none
        inv := fun x y ↦ by
          by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;>
            simp only [hx, hy, ↓reduceDIte, Option.some.injEq]
          · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
            · exact congrArg Subtype.val (((e.apply_symm_apply ⟨y, hy⟩).symm.trans
                (congrArg e (Subtype.ext h : e.symm ⟨y, hy⟩ = ⟨x, hx⟩)))).symm
            · exact congrArg Subtype.val (((e.symm_apply_apply ⟨x, hx⟩).symm.trans
                (congrArg e.symm (Subtype.ext h : e ⟨x, hx⟩ = ⟨y, hy⟩)))).symm
          · exact ⟨(fun h ↦ nomatch h), fun h ↦ (hy (h ▸ (e ⟨x, hx⟩).2)).elim⟩
          · exact ⟨fun h ↦ (hx (h ▸ (e.symm ⟨y, hy⟩).2)).elim, (fun h ↦ nomatch h)⟩
          · simp }⟩,
      Prod.ext
        (Finset.ext fun x ↦ by
          dsimp only [domRanFinset]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change (if hx : x ∈ A then some (e ⟨x, hx⟩).1 else none).isSome = true ↔ x ∈ A
          by_cases hx : x ∈ A <;> simp [hx])
        (Finset.ext fun y ↦ by
          dsimp only [domRanFinset]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change (if hy : y ∈ B then some (e.symm ⟨y, hy⟩).1 else none).isSome = true ↔ y ∈ B
          by_cases hy : y ∈ B <;> simp [hy])⟩
  left_inv α := Subtype.ext <| ext_mem_iff fun x y ↦ by
    change y ∈ (if hx : x ∈ A then some _ else none) ↔ y ∈ α.1.toPEquiv x
    split_ifs with hx
    · have hxS : (α.1.toPEquiv x).isSome := (mem_fst_of_domRanFinset α.2).mp hx
      rw [Option.mem_def, Option.some.injEq, Option.mem_def]
      exact ⟨fun hy ↦ hy ▸ (Option.some_get hxS).symm,
        fun hy ↦ Option.some.inj ((Option.some_get hxS).trans hy)⟩
    · exact ⟨(fun h ↦ nomatch Option.mem_def.mp h),
        fun hy ↦ (hx ((mem_fst_of_domRanFinset α.2).mpr
          (Option.isSome_iff_exists.mpr ⟨y, hy⟩))).elim⟩
  right_inv e := Equiv.ext fun x ↦ Subtype.ext <| by
    change (if h : x.1 ∈ A then some (e ⟨x.1, h⟩).1 else none).get _ = (e x).1
    simp only [x.2, ↓reduceDIte, Option.get_some]

private lemma card_equiv_finset {m : ℕ} (A B : Finset (Fin m)) :
    Fintype.card (A ≃ B) = if A.card = B.card then A.card.factorial else 0 := by
  split_ifs with h
  · have eA : A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
    have eB : B ≃ Fin A.card := Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans h.symm)
    have ePerm : (A ≃ B) ≃ Equiv.Perm (Fin A.card) :=
      ⟨fun f ↦ eA.symm.trans (f.trans eB), fun σ ↦ eA.trans (σ.trans eB.symm),
        fun f ↦ Equiv.ext fun x ↦ by simp, fun σ ↦ Equiv.ext fun i ↦ by simp⟩
    rw [Fintype.card_congr ePerm, Fintype.card_perm, Fintype.card_fin]
  · refine @Fintype.card_eq_zero (A ≃ B) _ ⟨fun f ↦ h ?_⟩
    simpa only [Fintype.card_coe] using Fintype.card_congr f

/-- Combinatorial cardinality of the finite symmetric inverse monoid:
$\lvert \mathcal{I}_m \rvert = \sum_{k=0}^m \binom{m}{k}^2 k!$. -/
theorem card_eq_sum (m : ℕ) :
    Fintype.card (SymmetricInverseMonoid m) =
      ∑ k ∈ Finset.range (m + 1), m.choose k ^ 2 * k.factorial := by
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv (domRanFinset (m := m))).symm,
    Fintype.card_sigma, Fintype.sum_prod_type]
  have hfib (A B : Finset (Fin m)) :
      Fintype.card {α : SymmetricInverseMonoid m // domRanFinset α = (A, B)} =
        if A.card = B.card then A.card.factorial else 0 := by
    rw [Fintype.card_congr (fiberEquiv A B), card_equiv_finset]
  simp_rw [hfib]
  have hinner (A : Finset (Fin m)) :
      (∑ B : Finset (Fin m), if A.card = B.card then A.card.factorial else 0) =
        m.choose A.card * A.card.factorial := by
    have hpow : Finset.univ.filter (fun B : Finset (Fin m) ↦ A.card = B.card) =
        Finset.powersetCard A.card (Finset.univ : Finset (Fin m)) := by
      ext B; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_univ,
        Finset.subset_univ, true_and, eq_comm]
    rw [← Finset.sum_filter, hpow, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
      smul_eq_mul]
  simp_rw [hinner]
  have hpart : (Finset.univ : Finset (Finset (Fin m))) =
      (Finset.range (m + 1)).biUnion
        (fun k ↦ Finset.powersetCard k (Finset.univ : Finset (Fin m))) := by
    ext A; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, true_iff]
    exact ⟨A.card, Nat.lt_succ_of_le (A.card_le_univ.trans_eq (Fintype.card_fin m)), rfl⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (m + 1)) : Set ℕ)
      (fun k ↦ Finset.powersetCard k (Finset.univ : Finset (Fin m))) := fun _ _ _ _ hij ↦
    Finset.disjoint_left.mpr fun _ hAi hAj ↦
      hij ((Finset.mem_powersetCard.mp hAi).2.symm.trans (Finset.mem_powersetCard.mp hAj).2)
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsumk : (∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
      m.choose A.card * A.card.factorial) =
      ∑ _A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)), m.choose k * k.factorial :=
    Finset.sum_congr rfl fun _ hA ↦ by rw [(Finset.mem_powersetCard.mp hA).2]
  rw [hsumk, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul, sq,
    mul_assoc]

end CombinatorialCardinality

/-! ### 4. Partial-Identity Compression and East's Bidirectional Reciprocity -/

section EastReciprocity

/-- Partial-identity compression isomorphism
$\mathrm{id}_A \mathcal{I}_n \mathrm{id}_A \simeq_* \mathcal{I}(A)$ for
$A \subseteq \mathrm{Fin}\,n$. -/
@[expose] noncomputable def localSubsemigroupPartialIdMulEquiv {n : ℕ} (A : Set (Fin n)) :
    Semigroup.localSubsemigroup (SymmetricInverseMonoid n) (partialId A) ≃*
      PartialPerm A :=
  (PaperLib.MulEquiv.localSubsemigroupCongr (mulEquivPartialPerm n) (partialId A)).trans
    (InverseSemigroup.PartialPerm.localSubsemigroupPartialIdMulEquiv A)

lemma localSubsemigroupPartialIdMulEquiv_def {n : ℕ} (A : Set (Fin n)) :
    localSubsemigroupPartialIdMulEquiv A =
      (PaperLib.MulEquiv.localSubsemigroupCongr (mulEquivPartialPerm n) (partialId A)).trans
        (InverseSemigroup.PartialPerm.localSubsemigroupPartialIdMulEquiv A) := rfl

@[grind =] theorem mem_toPEquiv_localSubsemigroupPartialIdMulEquiv_iff {n : ℕ}
    (A : Set (Fin n)) (γ : Semigroup.localSubsemigroup (SymmetricInverseMonoid n) (partialId A))
    {a b : A} :
    b ∈ (localSubsemigroupPartialIdMulEquiv A γ).toPEquiv a ↔ b.1 ∈ γ.1.toPEquiv a.1 :=
  InverseSemigroup.PartialPerm.mem_toPEquiv_localSubsemigroupPartialIdMulEquiv_iff A _

@[grind =] theorem mem_toPEquiv_localSubsemigroupPartialIdMulEquiv_symm_iff {n : ℕ}
    (A : Set (Fin n)) (δ : PartialPerm A) {x y : Fin n} :
    y ∈ ((localSubsemigroupPartialIdMulEquiv A).symm δ : SymmetricInverseMonoid n).toPEquiv x ↔
      ∃ (hx : x ∈ A) (hy : y ∈ A), ⟨y, hy⟩ ∈ δ.toPEquiv ⟨x, hx⟩ :=
  InverseSemigroup.PartialPerm.mem_toPEquiv_localSubsemigroupPartialIdMulEquiv_symm_iff A δ

@[simp, grind =] theorem rank_localSubsemigroupPartialIdMulEquiv {n : ℕ} (A : Set (Fin n))
    (γ : Semigroup.localSubsemigroup (SymmetricInverseMonoid n) (partialId A)) :
    InverseSemigroup.PartialPerm.rank (localSubsemigroupPartialIdMulEquiv A γ) = rank γ.1 :=
  InverseSemigroup.PartialPerm.rank_localSubsemigroupPartialIdMulEquiv A _

/-- If $\mathrm{rank}(\alpha^2) = \mathrm{rank}(\alpha)$, then
$\mathrm{dom}(\alpha) = \mathrm{ran}(\alpha)$. -/
theorem dom_eq_ran_of_rank_sq_eq {n : ℕ} {α : SymmetricInverseMonoid n}
    (hsq : rank (α ^ 2) = rank α) : α.dom = α.ran := by
  have hinter : (α.dom ∩ α.ran : Set (Fin n)) = α.dom :=
    eq_of_subset_of_natCard_le Set.inter_subset_left <| by
      rw [← rank_sq_eq_natCard_dom_inter_ran, hsq, rank_def]
  exact eq_of_subset_of_natCard_le (hinter ▸ Set.inter_subset_right)
    (by rw [← rank_eq_natCard_ran, ← rank_def])

/-- When $\mathrm{rank}(\alpha^2) = \mathrm{rank}(\alpha)$, $\alpha \mathcal{I}_n \alpha$ coincides
with $\mathrm{id}_{\mathrm{ran}(\alpha)} \mathcal{I}_n \mathrm{id}_{\mathrm{ran}(\alpha)}$. -/
theorem localSubsemigroup_eq_localSubsemigroup_partialId_ran {n : ℕ} {α : SymmetricInverseMonoid n}
    (hsq : rank (α ^ 2) = rank α) :
    Semigroup.localSubsemigroup (SymmetricInverseMonoid n) α =
      Semigroup.localSubsemigroup (SymmetricInverseMonoid n) (partialId α.ran) := by
  ext γ; rw [mem_localSubsemigroup_iff, mem_localSubsemigroup_iff, dom_partialId, ran_partialId,
    dom_eq_ran_of_rank_sq_eq hsq]

/-- Canonical semigroup isomorphism $\alpha \mathcal{I}_n \alpha \simeq_*
\mathcal{I}(\mathrm{ran}(\alpha))$ whenever $\mathrm{rank}(\alpha^2) = \mathrm{rank}(\alpha)$. -/
@[expose] noncomputable def localSubsemigroupMulEquivPartialPermRan {n : ℕ}
    (α : SymmetricInverseMonoid n) (hsq : rank (α ^ 2) = rank α) :
    Semigroup.localSubsemigroup (SymmetricInverseMonoid n) α ≃*
      PartialPerm α.ran :=
  (_root_.MulEquiv.subsemigroupCongr
    (localSubsemigroup_eq_localSubsemigroup_partialId_ran hsq)).trans
    (localSubsemigroupPartialIdMulEquiv α.ran)

lemma localSubsemigroupMulEquivPartialPermRan_def {n : ℕ} (α : SymmetricInverseMonoid n)
    (hsq : rank (α ^ 2) = rank α) :
    localSubsemigroupMulEquivPartialPermRan α hsq =
      (_root_.MulEquiv.subsemigroupCongr
        (localSubsemigroup_eq_localSubsemigroup_partialId_ran hsq)).trans
        (localSubsemigroupPartialIdMulEquiv α.ran) := rfl

@[grind =] theorem mem_toPEquiv_localSubsemigroupMulEquivPartialPermRan_iff {n : ℕ}
    (α : SymmetricInverseMonoid n) (hsq : rank (α ^ 2) = rank α)
    (γ : Semigroup.localSubsemigroup (SymmetricInverseMonoid n) α) {a b : α.ran} :
    b ∈ (localSubsemigroupMulEquivPartialPermRan α hsq γ).toPEquiv a ↔
      b.1 ∈ γ.1.toPEquiv a.1 :=
  mem_toPEquiv_localSubsemigroupPartialIdMulEquiv_iff α.ran _

@[grind =] theorem mem_toPEquiv_localSubsemigroupMulEquivPartialPermRan_symm_iff {n : ℕ}
    (α : SymmetricInverseMonoid n) (hsq : rank (α ^ 2) = rank α)
    (δ : PartialPerm α.ran) {x y : Fin n} :
    y ∈ ((localSubsemigroupMulEquivPartialPermRan α hsq).symm δ :
      SymmetricInverseMonoid n).toPEquiv x ↔
        ∃ (hx : x ∈ α.ran) (hy : y ∈ α.ran), ⟨y, hy⟩ ∈ δ.toPEquiv ⟨x, hx⟩ :=
  mem_toPEquiv_localSubsemigroupPartialIdMulEquiv_symm_iff α.ran δ

/-- Existence form of `localSubsemigroupMulEquivPartialPermRan`. -/
theorem nonempty_localSubsemigroup_mulEquiv_partialPerm_ran {n : ℕ} (α : SymmetricInverseMonoid n)
    (hsq : rank (α ^ 2) = rank α) :
    Nonempty (Semigroup.localSubsemigroup (SymmetricInverseMonoid n) α ≃*
      PartialPerm α.ran) :=
  ⟨localSubsemigroupMulEquivPartialPermRan α hsq⟩

/-- If $\mathrm{rank}(\alpha) = r$ and $\mathrm{rank}(\alpha^2) = \mathrm{rank}(\alpha)$, then
$\alpha \mathcal{I}_n \alpha \simeq_* \mathcal{I}_r$. -/
theorem nonempty_localSubsemigroup_mulEquiv_of_rank_sq_eq {n r : ℕ}
    (α : SymmetricInverseMonoid n) (hr : rank α = r) (hsq : rank (α ^ 2) = rank α) :
    Nonempty (Semigroup.localSubsemigroup (SymmetricInverseMonoid n) α ≃*
      SymmetricInverseMonoid r) := by
  classical
  have hcard : Fintype.card α.ran = r := by
    rw [← Nat.card_eq_fintype_card, ← rank_eq_natCard_ran, hr]
  exact ⟨(localSubsemigroupMulEquivPartialPermRan α hsq).trans
    ((InverseSemigroup.PartialPerm.equivCongr (Fintype.equivFinOfCardEq hcard)).trans
      (mulEquivPartialPerm r).symm)⟩

/-- **East's reciprocity (local subsemigroups as variants)**: for every $\alpha \in \mathcal{I}_n$
of rank $r = \mathrm{rank}(\alpha)$, there exists $c \in \mathcal{I}_r$ with
$\mathrm{rank}(c) = \mathrm{rank}(\alpha^2)$ such that
$\alpha \mathcal{I}_n \alpha \simeq_* \mathcal{I}_r^c$. -/
theorem exists_variant_mulEquiv_localSubsemigroup {n r : ℕ} (α : SymmetricInverseMonoid n)
    (hr : rank α = r) :
    ∃ c : SymmetricInverseMonoid r,
      rank c = rank (α ^ 2) ∧
        Nonempty (Semigroup.localSubsemigroup (SymmetricInverseMonoid n) α ≃*
          Semigroup.Variant (SymmetricInverseMonoid r) c) := by
  classical
  have hinv : IsSemigroupInverse α (star α) := _root_.InverseSemigroup.isSemigroupInverse_star α
  have hcard : Fintype.card α.dom = r := by rw [← Nat.card_eq_fintype_card, ← rank_def, hr]
  let θ : α.dom ≃ Fin r := Fintype.equivFinOfCardEq hcard
  let eSub := _root_.MulEquiv.subsemigroupCongr
    (congrArg (Semigroup.localSubsemigroup (SymmetricInverseMonoid n))
      (mul_star_self_eq_partialId_dom α))
  let Φ := eSub.trans ((localSubsemigroupPartialIdMulEquiv α.dom).trans
    ((InverseSemigroup.PartialPerm.equivCongr θ).trans (mulEquivPartialPerm r).symm))
  let w₀ : Semigroup.localSubsemigroup (SymmetricInverseMonoid n) (α * star α) :=
    ⟨α * α * star α, PaperLib.IsSemigroupInverse.mul_self_mul_mem_localSubsemigroup_left hinv⟩
  refine ⟨Φ w₀, ?_, ⟨(PaperLib.IsSemigroupInverse.localMulEquivVariantRight hinv).trans
    (PaperLib.MulEquiv.variantCongr Φ w₀)⟩⟩
  have hΦ_rank : rank (Φ w₀) = rank (α * α * star α) := by
    change rank ((mulEquivPartialPerm r).symm (InverseSemigroup.PartialPerm.equivCongr θ
      (localSubsemigroupPartialIdMulEquiv α.dom (eSub w₀)))) = _
    rw [rank_def, dom_mulEquivPartialPerm_symm, ← InverseSemigroup.PartialPerm.rank_def,
      InverseSemigroup.PartialPerm.rank_equivCongr, rank_localSubsemigroupPartialIdMulEquiv]
    rfl
  rw [hΦ_rank, sq]
  refine le_antisymm (rank_mul_le_left (α * α) (star α)) ?_
  have habsorb : (α * α * star α) * α = α * α := by
    calc (α * α * star α) * α = α * (α * star α * α) := by simp only [mul_assoc]
      _ = α * α := by rw [_root_.InverseSemigroup.mul_star_mul_self α]
  simpa only [habsorb] using rank_mul_le_left (α * α * star α) α

/-- The `Nat.card` of $\alpha \mathcal{I}_n \alpha$ equals $\lvert \mathcal{I}_m \rvert$ where
$m = \mathrm{rank}(\alpha)$. -/
theorem natCard_localSubsemigroup {n m : ℕ} (α : SymmetricInverseMonoid n) (hm : rank α = m) :
    Nat.card (Semigroup.localSubsemigroup (SymmetricInverseMonoid n) α) =
      Fintype.card (SymmetricInverseMonoid m) := by
  obtain ⟨c, _, ⟨φ⟩⟩ := exists_variant_mulEquiv_localSubsemigroup α hm
  rw [Nat.card_congr φ.toEquiv, Semigroup.natCard_variant, Nat.card_eq_fintype_card]

/-- Combinatorial formula for $\lvert \alpha \mathcal{I}_n \alpha \rvert$: if
$\mathrm{rank}(\alpha) = m$, then
$\lvert \alpha \mathcal{I}_n \alpha \rvert = \sum_{k=0}^m \binom{m}{k}^2 k!$. -/
theorem natCard_localSubsemigroup_eq_sum {n m : ℕ} (α : SymmetricInverseMonoid n)
    (hm : rank α = m) :
    Nat.card (Semigroup.localSubsemigroup (SymmetricInverseMonoid n) α) =
      ∑ k ∈ Finset.range (m + 1), m.choose k ^ 2 * k.factorial := by
  rw [natCard_localSubsemigroup α hm, card_eq_sum]

/-- **East's reciprocity (variants as local subsemigroups)**: for every $\alpha \in \mathcal{I}_n$
of rank $r = \mathrm{rank}(\alpha)$, there exists $\beta \in \mathcal{I}_{2n - r}$ with
$\mathrm{rank}(\beta) = n$ and $\mathrm{rank}(\beta^2) = r$ such that
$\mathcal{I}_n^\alpha \simeq_* \beta \mathcal{I}_{2n - r} \beta$. -/
theorem exists_localSubsemigroup_mulEquiv_variant {n r : ℕ} (α : SymmetricInverseMonoid n)
    (hr : rank α = r) :
    ∃ β : SymmetricInverseMonoid (2 * n - r),
      rank β = n ∧ rank (β ^ 2) = r ∧
        Nonempty (Semigroup.Variant (SymmetricInverseMonoid n) α ≃*
          Semigroup.localSubsemigroup (SymmetricInverseMonoid (2 * n - r)) β) := by
  classical
  have hr_le : r ≤ n := hr ▸ rank_le α
  let N := 2 * n - r
  let L : Set (Fin N) := {z : Fin N | z.1 < n}
  let W : Set (Fin N) := {z : Fin N | n ≤ z.1}
  let equivL : Fin n ≃ L :=
    ⟨fun x ↦ ⟨⟨x.1, by omega⟩, x.2⟩, fun z ↦ ⟨z.1.1, z.2⟩,
      fun _ ↦ rfl, fun _ ↦ Subtype.ext (Fin.ext rfl)⟩
  let equivW : Fin (n - r) ≃ W :=
    ⟨fun i ↦ ⟨⟨n + i.1, by omega⟩, Nat.le_add_right n i.1⟩,
      fun z ↦ ⟨z.1.1 - n, by have := z.1.2; have : n ≤ z.1.1 := z.2; omega⟩,
      fun i ↦ Fin.ext (Nat.add_sub_cancel_left n i.1),
      fun z ↦ Subtype.ext (Fin.ext (Nat.add_sub_of_le z.2))⟩
  have hcardCompl : Fintype.card {x : Fin n // x ∉ α.dom} = Fintype.card W := by
    have hdom : Fintype.card α.dom = r := by rw [← Nat.card_eq_fintype_card, ← rank_def, hr]
    have hc := Fintype.card_subtype_compl (fun x : Fin n ↦ x ∈ α.dom)
    have hW : Fintype.card W = n - r := (Fintype.card_congr equivW.symm).trans (Fintype.card_fin _)
    change Fintype.card {x : Fin n // ¬ x ∈ α.dom} = Fintype.card W
    rw [hc, Fintype.card_fin, hW]; exact congrArg (n - ·) hdom
  let η : {x : Fin n // x ∉ α.dom} ≃ W := Fintype.equivOfCardEq hcardCompl
  let gβ : L → Fin N := fun z ↦
    if hx : equivL.symm z ∈ α.dom then (equivL (domEquivRan α ⟨equivL.symm z, hx⟩).1).1
    else (η ⟨equivL.symm z, hx⟩).1
  have hgβ_inj : Function.Injective gβ := fun z₁ z₂ hEq ↦ by
    dsimp only [gβ] at hEq
    by_cases hx₁ : equivL.symm z₁ ∈ α.dom <;> by_cases hx₂ : equivL.symm z₂ ∈ α.dom <;>
      simp only [hx₁, hx₂, ↓reduceDIte] at hEq
    · exact equivL.symm.injective (congrArg Subtype.val
        ((domEquivRan α).injective (Subtype.ext (equivL.injective (Subtype.ext hEq)))))
    · have hlt : (equivL (domEquivRan α ⟨equivL.symm z₁, hx₁⟩).1).1.1 < n := (equivL _).2
      have hge : n ≤ (η ⟨equivL.symm z₂, hx₂⟩).1.1 := (η _).2
      have := congrArg Fin.val hEq; omega
    · have hge : n ≤ (η ⟨equivL.symm z₁, hx₁⟩).1.1 := (η _).2
      have hlt : (equivL (domEquivRan α ⟨equivL.symm z₂, hx₂⟩).1).1.1 < n := (equivL _).2
      have := congrArg Fin.val hEq; omega
    · exact equivL.symm.injective (congrArg Subtype.val (η.injective (Subtype.ext hEq)))
  let β : SymmetricInverseMonoid N := ofDomEmb L ⟨gβ, hgβ_inj⟩
  have hβ_dom : β.dom = L := dom_ofDomEmb L ⟨gβ, hgβ_inj⟩
  have hβ_mem_L {z w : Fin N} (hw : w ∈ L) :
      w ∈ β.toPEquiv z ↔ ∃ hz : z ∈ L, equivL.symm ⟨w, hw⟩ ∈ α.toPEquiv (equivL.symm ⟨z, hz⟩) := by
    rw [mem_toPEquiv_ofDomEmb_iff]
    refine ⟨fun ⟨hz, hg⟩ ↦ ⟨hz, ?_⟩, fun ⟨hz, hm⟩ ↦ ⟨hz, ?_⟩⟩
    · change (if hx : equivL.symm ⟨z, hz⟩ ∈ α.dom then _ else _) = w at hg
      by_cases hx : equivL.symm ⟨z, hz⟩ ∈ α.dom
      · simp only [hx, ↓reduceDIte] at hg
        have hwEq : equivL (domEquivRan α ⟨equivL.symm ⟨z, hz⟩, hx⟩).1 = ⟨w, hw⟩ := Subtype.ext hg
        have hyEq : (domEquivRan α ⟨equivL.symm ⟨z, hz⟩, hx⟩).1 = equivL.symm ⟨w, hw⟩ := by
          simpa only [Equiv.symm_apply_apply] using congrArg equivL.symm hwEq
        exact hyEq ▸ coe_domEquivRan_mem_toPEquiv α ⟨equivL.symm ⟨z, hz⟩, hx⟩
      · simp only [hx, ↓reduceDIte] at hg
        have hge : n ≤ (η ⟨equivL.symm ⟨z, hz⟩, hx⟩).1.1 := (η _).2
        have hlt : w.1 < n := hw; have := congrArg Fin.val hg; omega
    · have hx : equivL.symm ⟨z, hz⟩ ∈ α.dom := mem_dom_iff.mpr ⟨equivL.symm ⟨w, hw⟩, hm⟩
      change (if h : equivL.symm ⟨z, hz⟩ ∈ α.dom then _ else _) = w
      simp only [hx, ↓reduceDIte]
      have hyEq : (domEquivRan α ⟨equivL.symm ⟨z, hz⟩, hx⟩).1 = equivL.symm ⟨w, hw⟩ :=
        Option.some.inj
          ((toPEquiv_coe_dom α ⟨equivL.symm ⟨z, hz⟩, hx⟩).symm.trans (Option.mem_def.mp hm))
      rw [hyEq, equivL.apply_symm_apply]
  have hβ_rank : rank β = n := by
    rw [rank_def, hβ_dom]
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using Nat.card_congr equivL.symm
  have hβ_sq_equiv : (β ^ 2).dom ≃ α.dom :=
    { toFun := fun z ↦
        have hzL : z.1 ∈ L := by
          rw [← hβ_dom]; exact β.dom_mul_subset β (by simpa only [sq] using z.2)
        ⟨equivL.symm ⟨z.1, hzL⟩, by
          rcases mem_dom_iff.mp (show z.1 ∈ (β * β).dom by simpa only [sq] using z.2) with ⟨u, hu⟩
          rcases mem_toPEquiv_mul_iff.mp hu with ⟨w, hwz, huw⟩
          have hwL : w ∈ L := by rw [← hβ_dom]; exact mem_dom_iff.mpr ⟨u, huw⟩
          rcases (hβ_mem_L hwL).mp hwz with ⟨_, hm⟩
          exact mem_dom_iff.mpr ⟨equivL.symm ⟨w, hwL⟩, hm⟩⟩
      invFun := fun x ↦ ⟨(equivL x.1).1, by
        rw [sq, mem_dom_iff]; rcases mem_dom_iff.mp x.2 with ⟨y, hy⟩
        have hwz : (equivL y).1 ∈ β.toPEquiv (equivL x.1).1 := (hβ_mem_L (equivL y).2).mpr
          ⟨(equivL x.1).2, by
            rw [Subtype.coe_eta, Subtype.coe_eta, equivL.symm_apply_apply, equivL.symm_apply_apply]
            exact hy⟩
        have hyDom : (equivL y).1 ∈ β.dom := by rw [hβ_dom]; exact (equivL y).2
        rcases mem_dom_iff.mp hyDom with ⟨u, hu⟩
        exact ⟨u, mem_toPEquiv_mul_iff.mpr ⟨(equivL y).1, hwz, hu⟩⟩⟩
      left_inv := fun z ↦ Subtype.ext <| by
        dsimp only
        have hzL : z.1 ∈ L := by
          rw [← hβ_dom]; exact β.dom_mul_subset β (by simpa only [sq] using z.2)
        exact congrArg Subtype.val (equivL.apply_symm_apply ⟨z.1, hzL⟩)
      right_inv := fun x ↦ Subtype.ext <| by dsimp only; exact equivL.symm_apply_apply x.1 }
  have hβ_sq_rank : rank (β ^ 2) = r := by
    rw [rank_def, ← hr, rank_def]; exact Nat.card_congr hβ_sq_equiv
  have hinv : IsSemigroupInverse β (star β) := _root_.InverseSemigroup.isSemigroupInverse_star β
  let eSub := _root_.MulEquiv.subsemigroupCongr
    (congrArg (Semigroup.localSubsemigroup (SymmetricInverseMonoid N))
      ((mul_star_self_eq_partialId_dom β).trans (congrArg partialId hβ_dom)))
  let Ψ := eSub.trans ((localSubsemigroupPartialIdMulEquiv L).trans
    ((InverseSemigroup.PartialPerm.equivCongr equivL.symm).trans (mulEquivPartialPerm n).symm))
  let w₀ : Semigroup.localSubsemigroup (SymmetricInverseMonoid N) (β * star β) :=
    ⟨β * β * star β, PaperLib.IsSemigroupInverse.mul_self_mul_mem_localSubsemigroup_left hinv⟩
  have hΨw₀ : Ψ w₀ = α := ext_mem_iff fun x y ↦ by
    change y ∈ ((mulEquivPartialPerm n).symm (InverseSemigroup.PartialPerm.equivCongr equivL.symm
      (localSubsemigroupPartialIdMulEquiv L (eSub w₀)))).toPEquiv x ↔ y ∈ α.toPEquiv x
    rw [toPEquiv_mulEquivPartialPerm_symm_apply,
      InverseSemigroup.PartialPerm.mem_toPEquiv_equivCongr_iff, Equiv.symm_symm,
      mem_toPEquiv_localSubsemigroupPartialIdMulEquiv_iff]
    have hw₀_eq : (eSub w₀ : SymmetricInverseMonoid N) = β * partialId L := by
      change β * β * star β = β * partialId L
      rw [mul_assoc, mul_star_self_eq_partialId_dom, hβ_dom]
    rw [hw₀_eq, mem_toPEquiv_mul_iff]; simp only [mem_toPEquiv_partialId_iff]
    refine ⟨?_, fun hy ↦ ⟨(equivL y).1, (hβ_mem_L (equivL y).2).mpr ⟨(equivL x).2, ?_⟩,
      (equivL y).2, rfl⟩⟩
    · rintro ⟨u, hu, _, rfl⟩
      rcases (hβ_mem_L (equivL y).2).mp hu with ⟨hxL, hmem⟩
      have hxEq : equivL.symm ⟨(equivL x).1, hxL⟩ = x := by
        rw [Subtype.coe_eta, equivL.symm_apply_apply]
      have hyEq : equivL.symm ⟨(equivL y).1, (equivL y).2⟩ = y := by
        rw [Subtype.coe_eta, equivL.symm_apply_apply]
      rwa [hxEq, hyEq] at hmem
    · rw [Subtype.coe_eta, Subtype.coe_eta, equivL.symm_apply_apply, equivL.symm_apply_apply]
      exact hy
  exact ⟨β, hβ_rank, hβ_sq_rank, ⟨(Semigroup.Variant.congr hΨw₀.symm).trans
    ((PaperLib.MulEquiv.variantCongr Ψ w₀).symm.trans
      (PaperLib.IsSemigroupInverse.localMulEquivVariantRight hinv).symm)⟩⟩

/-- **Coincidence of isomorphism classes**: a semigroup $T$ is isomorphic to a local subsemigroup
$\alpha \mathcal{I}_n \alpha$ of some finite symmetric inverse monoid iff $T$ is isomorphic to a
sandwich variant $\mathcal{I}_m^c$ of some finite symmetric inverse monoid. -/
theorem exists_localSubsemigroup_mulEquiv_iff_exists_variant (T : Type*) [Semigroup T] :
    (∃ n : ℕ, ∃ α : SymmetricInverseMonoid n,
      Nonempty (T ≃* Semigroup.localSubsemigroup (SymmetricInverseMonoid n) α)) ↔
    (∃ m : ℕ, ∃ c : SymmetricInverseMonoid m,
      Nonempty (T ≃* Semigroup.Variant (SymmetricInverseMonoid m) c)) :=
  ⟨fun ⟨_, α, ⟨φ⟩⟩ ↦ let ⟨c, _, ⟨ψ⟩⟩ := exists_variant_mulEquiv_localSubsemigroup α rfl
    ⟨rank α, c, ⟨φ.trans ψ⟩⟩,
   fun ⟨m, c, ⟨φ⟩⟩ ↦ let ⟨β, _, _, ⟨ψ⟩⟩ := exists_localSubsemigroup_mulEquiv_variant c rfl
    ⟨2 * m - rank c, β, ⟨φ.trans ψ⟩⟩⟩

end EastReciprocity

/-! ### 5. Tsyaputa's Variant Isomorphism Theorem and Local Subsemigroup Classification -/

section TsyaputaClassification

private lemma exists_perm_extending_subtype_equiv {r : ℕ} {P Q : Set (Fin r)} (e : P ≃ Q) :
    ∃ σ : Equiv.Perm (Fin r), (∀ x : P, σ x.1 = (e x).1) ∧ (∀ x, x ∉ P → σ x ∉ Q) := by
  classical
  have hcard : Fintype.card {x : Fin r // x ∉ P} = Fintype.card {y : Fin r // y ∉ Q} := by
    have h1 := Fintype.card_subtype_compl (fun x : Fin r ↦ x ∈ P)
    have h2 := Fintype.card_subtype_compl (fun y : Fin r ↦ y ∈ Q)
    change Fintype.card {x : Fin r // ¬ x ∈ P} = Fintype.card {y : Fin r // ¬ y ∈ Q}
    rw [h1, h2]; exact congrArg (Fintype.card (Fin r) - ·) (Fintype.card_congr e)
  let e' : {x : Fin r // x ∉ P} ≃ {y : Fin r // y ∉ Q} := Fintype.equivOfCardEq hcard
  refine ⟨{ toFun := fun x ↦ if hx : x ∈ P then (e ⟨x, hx⟩).1 else (e' ⟨x, hx⟩).1
            invFun := fun y ↦ if hy : y ∈ Q then (e.symm ⟨y, hy⟩).1 else (e'.symm ⟨y, hy⟩).1
            left_inv := fun x ↦ by
              by_cases hx : x ∈ P
              · simp only [hx, ↓reduceDIte, (e ⟨x, hx⟩).2]
                exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
              · simp only [hx, ↓reduceDIte, (e' ⟨x, hx⟩).2]
                exact congrArg Subtype.val (e'.symm_apply_apply ⟨x, hx⟩)
            right_inv := fun y ↦ by
              by_cases hy : y ∈ Q
              · simp only [hy, ↓reduceDIte, (e.symm ⟨y, hy⟩).2]
                exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
              · simp only [hy, ↓reduceDIte, (e'.symm ⟨y, hy⟩).2]
                exact congrArg Subtype.val (e'.apply_symm_apply ⟨y, hy⟩) }, fun x ↦ ?_,
    fun x hx ↦ ?_⟩
  · change (if hx : x.1 ∈ P then (e ⟨x.1, hx⟩).1 else (e' ⟨x.1, hx⟩).1) = (e x).1
    simp only [x.2, ↓reduceDIte]
  · change (if h : x ∈ P then (e ⟨x, h⟩).1 else (e' ⟨x, h⟩).1) ∉ Q
    simp only [hx, ↓reduceDIte]; exact (e' ⟨x, hx⟩).2

private lemma exists_sandwich_eq_iff_rank_le {r : ℕ} (w z : SymmetricInverseMonoid r) :
    (∃ x y : SymmetricInverseMonoid r, x * w * y = z) ↔ rank z ≤ rank w := by
  refine ⟨fun ⟨x, y, h⟩ ↦ h ▸ (rank_mul_le_left (x * w) y).trans (rank_mul_le_right x w),
    fun hle ↦ ?_⟩
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa only [rank_def, Nat.card_eq_fintype_card] using hle :
      Fintype.card z.dom ≤ Fintype.card w.dom)
  let x := ofDomEmb z.dom ⟨fun a ↦ (f a).1, fun _ _ h ↦ f.injective (Subtype.ext h)⟩
  let h : z.dom → Fin r := fun a ↦ (domEquivRan w (f a)).1
  have h_inj : Function.Injective h := fun _ _ hEq ↦
    f.injective ((domEquivRan w).injective (Subtype.ext hEq))
  let W₀ : Set (Fin r) := Set.range h
  let eW : z.dom ≃ W₀ := Equiv.ofInjective h h_inj
  let y := ofDomEmb W₀ ⟨fun u ↦ (domEquivRan z (eW.symm u)).1,
    fun _ _ hEq ↦ eW.symm.injective ((domEquivRan z).injective (Subtype.ext hEq))⟩
  refine ⟨x, y, ext_mem_iff fun t s ↦ ?_⟩
  simp only [mem_toPEquiv_mul_iff, x, y, mem_toPEquiv_ofDomEmb_iff]
  refine ⟨?_, fun hts ↦ ?_⟩
  · rintro ⟨m, ⟨u, ⟨ht, rfl⟩, hmu⟩, hmW, hs⟩
    change (domEquivRan z (eW.symm ⟨m, hmW⟩)).1 = s at hs
    have hmEq : m = h ⟨t, ht⟩ := Option.some.inj
      ((Option.mem_def.mp hmu).symm.trans (toPEquiv_coe_dom w (f ⟨t, ht⟩)))
    have hsymm : eW.symm ⟨m, hmW⟩ = ⟨t, ht⟩ :=
      (congrArg eW.symm (Subtype.ext hmEq.symm : eW ⟨t, ht⟩ = ⟨m, hmW⟩)).symm.trans
        (eW.symm_apply_apply ⟨t, ht⟩)
    rw [hsymm] at hs; exact hs ▸ coe_domEquivRan_mem_toPEquiv z ⟨t, ht⟩
  · have ht : t ∈ z.dom := mem_dom_iff.mpr ⟨s, hts⟩
    have hsEq : (domEquivRan z ⟨t, ht⟩).1 = s :=
      Option.some.inj ((toPEquiv_coe_dom z ⟨t, ht⟩).symm.trans (Option.mem_def.mp hts))
    refine ⟨h ⟨t, ht⟩, ⟨(f ⟨t, ht⟩).1, ⟨ht, rfl⟩, coe_domEquivRan_mem_toPEquiv w (f ⟨t, ht⟩)⟩,
      ⟨⟨t, ht⟩, rfl⟩, ?_⟩
    change (domEquivRan z (eW.symm ⟨h ⟨t, ht⟩, ⟨⟨t, ht⟩, rfl⟩⟩)).1 = s
    have hsymm : eW.symm ⟨h ⟨t, ht⟩, ⟨⟨t, ht⟩, rfl⟩⟩ = ⟨t, ht⟩ :=
      (congrArg eW.symm (Subtype.ext rfl : eW ⟨t, ht⟩ = ⟨h ⟨t, ht⟩, ⟨⟨t, ht⟩, rfl⟩⟩)).symm.trans
        (eW.symm_apply_apply ⟨t, ht⟩)
    rw [hsymm, hsEq]

private lemma rank_partialId_lt {r k : ℕ} (hk : k ≤ r) :
    rank (partialId {i : Fin r | i.1 < k}) = k := by
  rw [rank_partialId]
  let eqv : ({i : Fin r | i.1 < k} : Set (Fin r)) ≃ Fin k :=
    ⟨fun i ↦ ⟨i.1.1, i.2⟩, fun j ↦ ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩, j.2⟩,
      fun _ ↦ Subtype.ext (Fin.ext rfl), fun _ ↦ Fin.ext rfl⟩
  exact (Nat.card_congr eqv).trans (by simp only [Nat.card_eq_fintype_card, Fintype.card_fin])

/-- **Tsyaputa's variant isomorphism theorem**: for any $c, d \in \mathcal{I}_r$,
$\mathcal{I}_r^c \simeq_* \mathcal{I}_r^d \iff \mathrm{rank}(c) = \mathrm{rank}(d)$. -/
theorem nonempty_variant_mulEquiv_iff_rank_eq {r : ℕ} {c d : SymmetricInverseMonoid r} :
    Nonempty (Semigroup.Variant (SymmetricInverseMonoid r) c ≃*
      Semigroup.Variant (SymmetricInverseMonoid r) d) ↔ rank c = rank d := by
  refine ⟨?_, fun hrank ↦ ?_⟩
  · rintro ⟨φ⟩; classical
    have hsqEquiv : {u : Semigroup.Variant (SymmetricInverseMonoid r) c // ∃ x y, x * y = u} ≃
        {v : Semigroup.Variant (SymmetricInverseMonoid r) d // ∃ x y, x * y = v} :=
      ⟨fun u ↦ ⟨φ u.1, let ⟨x, y, hxy⟩ := u.2; ⟨φ x, φ y, by rw [← map_mul, hxy]⟩⟩,
        fun v ↦ ⟨φ.symm v.1, let ⟨x, y, hxy⟩ := v.2; ⟨φ.symm x, φ.symm y, by rw [← map_mul, hxy]⟩⟩,
        fun u ↦ Subtype.ext (φ.symm_apply_apply u.1),
        fun v ↦ Subtype.ext (φ.apply_symm_apply v.1)⟩
    have hsubEquiv (w : SymmetricInverseMonoid r) :
        {u : Semigroup.Variant (SymmetricInverseMonoid r) w // ∃ x y, x * y = u} ≃
          {z : SymmetricInverseMonoid r // rank z ≤ rank w} :=
      ⟨fun u ↦ ⟨u.1.val, (exists_sandwich_eq_iff_rank_le w u.1.val).mp <|
          let ⟨x, y, hxy⟩ := u.2; ⟨x.val, y.val, congrArg Semigroup.Variant.val hxy⟩⟩,
        fun z ↦ ⟨⟨z.1⟩, let ⟨x, y, hxy⟩ := (exists_sandwich_eq_iff_rank_le w z.1).mpr z.2
          ⟨⟨x⟩, ⟨y⟩, Semigroup.Variant.ext hxy⟩⟩,
        fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
    have hcardEq : Nat.card {z : SymmetricInverseMonoid r | rank z ≤ rank c} =
        Nat.card {z : SymmetricInverseMonoid r | rank z ≤ rank d} :=
      Nat.card_congr ((hsubEquiv c).symm.trans (hsqEquiv.trans (hsubEquiv d)))
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let e := partialId {i : Fin r | i.1 < rank d}
      have he : rank e = rank d := rank_partialId_lt (rank_le d)
      have hsub : {z : SymmetricInverseMonoid r | rank z ≤ rank c} ⊆
          {z : SymmetricInverseMonoid r | rank z ≤ rank d} := fun _ hz ↦ le_trans hz hlt.le
      have hEqSet := eq_of_subset_of_natCard_le hsub hcardEq.symm.le
      have he_mem : e ∈ {z : SymmetricInverseMonoid r | rank z ≤ rank d} := he.le
      rw [← hEqSet] at he_mem; change rank e ≤ rank c at he_mem; omega
    · let e := partialId {i : Fin r | i.1 < rank c}
      have he : rank e = rank c := rank_partialId_lt (rank_le c)
      have hsub : {z : SymmetricInverseMonoid r | rank z ≤ rank d} ⊆
          {z : SymmetricInverseMonoid r | rank z ≤ rank c} := fun _ hz ↦ le_trans hz hgt.le
      have hEqSet := eq_of_subset_of_natCard_le hsub hcardEq.le
      have he_mem : e ∈ {z : SymmetricInverseMonoid r | rank z ≤ rank c} := he.le
      rw [← hEqSet] at he_mem; change rank e ≤ rank d at he_mem; omega
  · classical
    let eDom : c.dom ≃ d.dom := Fintype.equivOfCardEq
      (by simpa only [rank_def, Nat.card_eq_fintype_card] using hrank)
    obtain ⟨σ, hσ, hσ_compl⟩ := exists_perm_extending_subtype_equiv eDom
    let eRan : d.ran ≃ c.ran := (domEquivRan d).symm.trans (eDom.symm.trans (domEquivRan c))
    obtain ⟨τ, hτ, _⟩ := exists_perm_extending_subtype_equiv eRan
    let u : (SymmetricInverseMonoid r)ˣ := ⟨ofPerm σ, ofPerm σ⁻¹,
      by rw [← ofPerm_mul, inv_mul_cancel, ofPerm_one],
      by rw [← ofPerm_mul, mul_inv_cancel, ofPerm_one]⟩
    let v : (SymmetricInverseMonoid r)ˣ := ⟨ofPerm τ, ofPerm τ⁻¹,
      by rw [← ofPerm_mul, inv_mul_cancel, ofPerm_one],
      by rw [← ofPerm_mul, mul_inv_cancel, ofPerm_one]⟩
    have hc_eq : c = (u : SymmetricInverseMonoid r) * d * (v : SymmetricInverseMonoid r) :=
      ext_mem_iff fun x z ↦ by
        change z ∈ c.toPEquiv x ↔ z ∈ (ofPerm σ * d * ofPerm τ).toPEquiv x
        simp only [mem_toPEquiv_mul_iff, mem_toPEquiv_ofPerm_iff]
        by_cases hx : x ∈ c.dom
        · refine ⟨fun hxz ↦ ?_, ?_⟩
          · have hzEq : (domEquivRan c ⟨x, hx⟩).1 = z :=
              Option.some.inj ((toPEquiv_coe_dom c ⟨x, hx⟩).symm.trans (Option.mem_def.mp hxz))
            let w := domEquivRan d (eDom ⟨x, hx⟩)
            refine ⟨w.1, ⟨σ x, rfl, hσ ⟨x, hx⟩ ▸ coe_domEquivRan_mem_toPEquiv d (eDom ⟨x, hx⟩)⟩, ?_⟩
            rw [hτ w]; change z = (domEquivRan c (eDom.symm ((domEquivRan d).symm w))).1
            simp only [w, Equiv.symm_apply_apply, hzEq]
          · rintro ⟨w, ⟨_, rfl, hdw⟩, rfl⟩
            rw [hσ ⟨x, hx⟩] at hdw
            obtain rfl : w = (domEquivRan d (eDom ⟨x, hx⟩)).1 := Option.some.inj
              ((Option.mem_def.mp hdw).symm.trans (toPEquiv_coe_dom d (eDom ⟨x, hx⟩)))
            rw [hτ (domEquivRan d (eDom ⟨x, hx⟩))]
            change (domEquivRan c (eDom.symm ((domEquivRan d).symm _))).1 ∈ c.toPEquiv x
            simp only [Equiv.symm_apply_apply]; exact coe_domEquivRan_mem_toPEquiv c ⟨x, hx⟩
        · exact ⟨fun hxz ↦ (hx (mem_dom_iff.mpr ⟨z, hxz⟩)).elim,
            fun ⟨w, ⟨_, rfl, hdw⟩, _⟩ ↦ (hσ_compl x hx (mem_dom_iff.mpr ⟨w, hdw⟩)).elim⟩
    exact ⟨(Semigroup.Variant.congr hc_eq).trans (Semigroup.Variant.unitsMulEquiv d u v)⟩

/-- **Classification of local subsemigroups of $\mathcal{I}_n$**: for $\alpha, \beta \in
\mathcal{I}_n$ with $\mathrm{rank}(\alpha) = \mathrm{rank}(\beta)$,
$\alpha \mathcal{I}_n \alpha \simeq_* \beta \mathcal{I}_n \beta \iff
\mathrm{rank}(\alpha^2) = \mathrm{rank}(\beta^2)$. -/
theorem nonempty_localSubsemigroup_mulEquiv_iff {n : ℕ} {α β : SymmetricInverseMonoid n}
    (hr : rank α = rank β) :
    Nonempty (Semigroup.localSubsemigroup (SymmetricInverseMonoid n) α ≃*
      Semigroup.localSubsemigroup (SymmetricInverseMonoid n) β) ↔
      rank (α ^ 2) = rank (β ^ 2) := by
  obtain ⟨c, hc, ⟨φ_α⟩⟩ := exists_variant_mulEquiv_localSubsemigroup α rfl
  obtain ⟨d, hd, ⟨φ_β⟩⟩ := exists_variant_mulEquiv_localSubsemigroup β hr.symm
  rw [← hc, ← hd, ← nonempty_variant_mulEquiv_iff_rank_eq]
  exact ⟨fun ⟨ψ⟩ ↦ ⟨φ_α.symm.trans (ψ.trans φ_β)⟩, fun ⟨ψ⟩ ↦ ⟨φ_α.trans (ψ.trans φ_β.symm)⟩⟩

/-- Every pair $(r, k)$ with $k \le r$ and $2 r - k \le n$ is realized by an element
$\alpha \in \mathcal{I}_n$ with $\mathrm{rank}(\alpha) = r$ and $\mathrm{rank}(\alpha^2) = k$. -/
theorem exists_rank_and_rank_sq_eq {n r k : ℕ} (hkr : k ≤ r) (hn : 2 * r - k ≤ n) :
    ∃ α : SymmetricInverseMonoid n, rank α = r ∧ rank (α ^ 2) = k := by
  let c : SymmetricInverseMonoid r := partialId {i : Fin r | i.1 < k}
  obtain ⟨β, hβ_rank, hβ_sq, -⟩ :=
    exists_localSubsemigroup_mulEquiv_variant c (rank_partialId_lt hkr)
  let M := 2 * r - k
  let S : Set (Fin n) := {x : Fin n | x.1 < M}
  let eSM : S ≃ Fin M := ⟨fun x ↦ ⟨x.1.1, x.2⟩, fun y ↦ ⟨⟨y.1, Nat.lt_of_lt_of_le y.2 hn⟩, y.2⟩,
    fun _ ↦ Subtype.ext (Fin.ext rfl), fun _ ↦ Fin.ext rfl⟩
  let embedHom : SymmetricInverseMonoid M →ₙ* SymmetricInverseMonoid n :=
    { toFun := fun γ ↦ ((localSubsemigroupPartialIdMulEquiv S).symm
        (InverseSemigroup.PartialPerm.equivCongr eSM.symm (mulEquivPartialPerm M γ))).1
      map_mul' := fun _ _ ↦ by rw [map_mul, map_mul, map_mul]; rfl }
  have hrank_embed (γ : SymmetricInverseMonoid M) : rank (embedHom γ) = rank γ := by
    let δ := InverseSemigroup.PartialPerm.equivCongr eSM.symm (mulEquivPartialPerm M γ)
    have h1 := rank_localSubsemigroupPartialIdMulEquiv S
      ((localSubsemigroupPartialIdMulEquiv S).symm δ)
    rw [_root_.MulEquiv.apply_symm_apply] at h1
    change rank (((localSubsemigroupPartialIdMulEquiv S).symm δ :
      Semigroup.localSubsemigroup _ _) : SymmetricInverseMonoid n) = rank γ
    rw [← h1]
    simp only [δ, InverseSemigroup.PartialPerm.rank_equivCongr, ← rank_eq_partialPerm_rank]
  exact ⟨embedHom β, by rw [hrank_embed, hβ_rank], by rw [sq, ← map_mul, ← sq, hrank_embed, hβ_sq]⟩

end TsyaputaClassification

/-! ### 6. Concrete `[Nontrivial]` and Sharpness Witnesses on $\mathcal{I}_2$ and $\mathcal{I}_3$ -/

section SharpnessWitnesses

/-- Sharpness of mutual invertibility inside $\mathcal{I}_2$: $a = \mathrm{id}_{\{0\}}$ and
$b = \mathrm{id}_{\{1\}}$ satisfy `IsSemigroupInverse a a`, `IsSemigroupInverse b b`,
`IsIdempotentElem (a * b)`, and `IsIdempotentElem (b * a)`, yet both $a \mathcal{I}_2 b$ and
$b \mathcal{I}_2 a$ differ from $(a b) \mathcal{I}_2 (a b)$ and $(b a) \mathcal{I}_2 (b a)$. -/
theorem twoSidedSet_partialId_zero_one_ne :
    let a : SymmetricInverseMonoid 2 := partialId {(0 : Fin 2)}
    let b : SymmetricInverseMonoid 2 := partialId {(1 : Fin 2)}
    IsSemigroupInverse a a ∧ IsSemigroupInverse b b ∧
      IsIdempotentElem (a * b) ∧ IsIdempotentElem (b * a) ∧
      Semigroup.twoSidedSet (SymmetricInverseMonoid 2) a b ≠
        (Semigroup.localSubsemigroup (SymmetricInverseMonoid 2) (a * b) :
          Set (SymmetricInverseMonoid 2)) ∧
      Semigroup.twoSidedSet (SymmetricInverseMonoid 2) b a ≠
        (Semigroup.localSubsemigroup (SymmetricInverseMonoid 2) (b * a) :
          Set (SymmetricInverseMonoid 2)) := by
  dsimp only
  let a : SymmetricInverseMonoid 2 := partialId {(0 : Fin 2)}
  let b : SymmetricInverseMonoid 2 := partialId {(1 : Fin 2)}
  have hinter01 : ({(0 : Fin 2)} ∩ {(1 : Fin 2)} : Set (Fin 2)) = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl, h⟩; exact absurd h (by decide)
  have hab : a * b = ⊥ := by
    change partialId {(0 : Fin 2)} * partialId {(1 : Fin 2)} = ⊥
    rw [partialId_mul_partialId, hinter01, partialId_empty]
  have hba : b * a = ⊥ := by
    change partialId {(1 : Fin 2)} * partialId {(0 : Fin 2)} = ⊥
    rw [partialId_mul_partialId, Set.inter_comm, hinter01, partialId_empty]
  have ha2 : a * a = a := (isIdempotentElem_partialId {(0 : Fin 2)}).eq
  have hb2 : b * b = b := (isIdempotentElem_partialId {(1 : Fin 2)}).eq
  refine ⟨⟨by rw [ha2, ha2], by rw [ha2, ha2]⟩, ⟨by rw [hb2, hb2], by rw [hb2, hb2]⟩,
    by rw [hab]; exact bot_mul ⊥, by rw [hba]; exact bot_mul ⊥, ?_, ?_⟩
  · intro hEq
    let τ : SymmetricInverseMonoid 2 := ofPerm (Equiv.swap (0 : Fin 2) 1)
    have hmem : a * τ * b ∈ Semigroup.twoSidedSet (SymmetricInverseMonoid 2) a b := ⟨τ, rfl⟩
    rw [hEq, SetLike.mem_coe, hab, Semigroup.mem_localSubsemigroup_iff] at hmem
    rcases hmem with ⟨_, hu⟩; rw [bot_mul, bot_mul] at hu
    have h01 : (1 : Fin 2) ∈ (a * τ * b).toPEquiv 0 := by
      simp only [a, b, τ, mem_toPEquiv_mul_iff, mem_toPEquiv_partialId_iff,
        mem_toPEquiv_ofPerm_iff]
      exact ⟨1, ⟨0, ⟨Set.mem_singleton 0, rfl⟩, by decide⟩, Set.mem_singleton 1, rfl⟩
    rw [← hu] at h01
    exact nomatch (PEquiv.bot_apply (0 : Fin 2)).symm.trans (Option.mem_def.mp h01)
  · intro hEq
    let τ : SymmetricInverseMonoid 2 := ofPerm (Equiv.swap (0 : Fin 2) 1)
    have hmem : b * τ * a ∈ Semigroup.twoSidedSet (SymmetricInverseMonoid 2) b a := ⟨τ, rfl⟩
    rw [hEq, SetLike.mem_coe, hba, Semigroup.mem_localSubsemigroup_iff] at hmem
    rcases hmem with ⟨_, hu⟩; rw [bot_mul, bot_mul] at hu
    have h10 : (0 : Fin 2) ∈ (b * τ * a).toPEquiv 1 := by
      simp only [a, b, τ, mem_toPEquiv_mul_iff, mem_toPEquiv_partialId_iff,
        mem_toPEquiv_ofPerm_iff]
      exact ⟨0, ⟨1, ⟨Set.mem_singleton 1, rfl⟩, by decide⟩, Set.mem_singleton 0, rfl⟩
    rw [← hu] at h10
    exact nomatch (PEquiv.bot_apply (1 : Fin 2)).symm.trans (Option.mem_def.mp h10)

/-- Concrete rank-$2$ sharpness witness on $\mathcal{I}_3$: $\alpha = e_2 = \mathrm{id}_{\{0, 1\}}$
and $\beta = e_2 \cdot (1\;2)$ both have rank $2$ and nontrivial local subsemigroups of size $7$,
yet $\mathrm{rank}(\alpha^2) = 2 \ne 1 = \mathrm{rank}(\beta^2)$, so
$\alpha \mathcal{I}_3 \alpha \not\simeq_* \beta \mathcal{I}_3 \beta$. -/
theorem exists_rank_two_not_localSubsemigroup_mulEquiv :
    ∃ α β : SymmetricInverseMonoid 3,
      Nontrivial (Semigroup.localSubsemigroup (SymmetricInverseMonoid 3) α) ∧
      Nontrivial (Semigroup.localSubsemigroup (SymmetricInverseMonoid 3) β) ∧
      rank α = 2 ∧ rank β = 2 ∧ rank (α ^ 2) = 2 ∧ rank (β ^ 2) = 1 ∧
      ¬ Nonempty (Semigroup.localSubsemigroup (SymmetricInverseMonoid 3) α ≃*
        Semigroup.localSubsemigroup (SymmetricInverseMonoid 3) β) := by
  let α : SymmetricInverseMonoid 3 := eGen 2
  let β : SymmetricInverseMonoid 3 := eGen 2 * ofPerm (Equiv.swap (1 : Fin 3) 2)
  have hα_rank : rank α = 2 := by
    rw [rank_def, dom_eGen]
    let eqv : ({(2 : Fin 3)}ᶜ : Set (Fin 3)) ≃ Fin 2 :=
      ⟨fun x ↦ ⟨x.1.1, by
          have hx3 := x.1.2; have : x.1.1 ≠ 2 := fun h ↦ x.2 (Fin.ext h); omega⟩,
        fun i ↦ ⟨⟨i.1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega⟩,
        fun _ ↦ Subtype.ext (Fin.ext rfl), fun _ ↦ Fin.ext rfl⟩
    exact (Nat.card_congr eqv).trans (by simp only [Nat.card_eq_fintype_card, Fintype.card_fin])
  have hβ_dom : β.dom = {(2 : Fin 3)}ᶜ := Set.ext fun x ↦ by
    simp only [β, mem_dom_iff, mem_toPEquiv_mul_iff, mem_toPEquiv_eGen_iff,
      mem_toPEquiv_ofPerm_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, ⟨hx, _⟩, _⟩ ↦ hx, fun hx ↦ ⟨Equiv.swap (1 : Fin 3) 2 x, x, ⟨hx, rfl⟩, rfl⟩⟩
  have hβ_rank : rank β = 2 := by rw [rank_def, hβ_dom, ← dom_eGen, ← rank_def]; exact hα_rank
  have hα_sq : rank (α ^ 2) = 2 := by rw [sq, eGen_mul_eGen]; exact hα_rank
  have hβ_ran : β.ran = {(1 : Fin 3)}ᶜ := Set.ext fun y ↦ by
    simp only [β, mem_ran_iff, mem_toPEquiv_mul_iff, mem_toPEquiv_eGen_iff,
      mem_toPEquiv_ofPerm_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hy1 ↦ ⟨Equiv.swap (1 : Fin 3) 2 y, Equiv.swap (1 : Fin 3) 2 y,
      ⟨fun hEq ↦ hy1 (by simpa using congrArg (Equiv.swap (1 : Fin 3) 2) hEq), rfl⟩, by simp⟩⟩
    rintro ⟨_, _, ⟨hx2, rfl⟩, rfl⟩ hy1
    exact hx2 (by simpa using congrArg (Equiv.swap (1 : Fin 3) 2) hy1)
  have hinter : (β.dom ∩ β.ran : Set (Fin 3)) = {(0 : Fin 3)} := by
    rw [hβ_dom, hβ_ran]; ext x; fin_cases x <;> decide
  have hβ_sq : rank (β ^ 2) = 1 := by
    rw [rank_sq_eq_natCard_dom_inter_ran, hinter]; exact Nat.card_unique
  have hcard2 : 1 < Fintype.card (SymmetricInverseMonoid 2) := by rw [card_eq_sum 2]; decide
  refine ⟨α, β,
    Finite.one_lt_card_iff_nontrivial.mp ((natCard_localSubsemigroup α hα_rank).symm ▸ hcard2),
    Finite.one_lt_card_iff_nontrivial.mp ((natCard_localSubsemigroup β hβ_rank).symm ▸ hcard2),
    hα_rank, hβ_rank, hα_sq, hβ_sq, ?_⟩
  rw [nonempty_localSubsemigroup_mulEquiv_iff (hα_rank.trans hβ_rank.symm), hα_sq, hβ_sq]; decide

end SharpnessWitnesses

end SymmetricInverseMonoid

end PaperLib
