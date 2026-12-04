module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.QuotientGroup.Defs

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.GroupTheory.DoubleCoset.Identity
import TauCeti.GroupTheory.DoubleCoset.Normalizer

/-!
# Pointwise Multiplication, Collapse Criteria, and Normalizer Actions on Double Cosets

This module develops the multiplicative calculus of double cosets over monoids and groups, exact
collapse criteria reducing a product of two double cosets to a single double coset or reducing a
self-double coset $H g H$ to a single left or right coset, and the commuting bimodule actions of
normalizers and Weyl-type normalizer quotients on double-coset quotients $H \backslash G / K$.
All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.DoubleCoset.instMulActionNormalizerLeft`,
  `PaperLib.DoubleCoset.instMulActionNormalizerRightOp`,
  `PaperLib.DoubleCoset.instSMulCommClassNormalizer`,
  `PaperLib.DoubleCoset.instMulActionNormalizerQuotientLeft`: commuting left `Subgroup.normalizer`
  and opposite right `Subgroup.normalizer` actions on `DoubleCoset.Quotient (H : Set G) K`,
  together with the descended left action of `N_G(H) ⧸ H` (scoped in `PaperLib.DoubleCoset`).
- `PaperLib.DoubleCoset.normalizerQuotientEmbedding`: canonical orbit embedding
  $N_G(H) / H \hookrightarrow H \backslash G / H$ acting on the identity double coset `mk H H 1`.

## Main results

- `PaperLib.DoubleCoset.doubleCoset_mul_doubleCoset_eq_mul`,
  `PaperLib.DoubleCoset.doubleCoset_mul_doubleCoset_eq_iUnion`,
  `PaperLib.DoubleCoset.doubleCoset_mul_subset_doubleCoset_mul_doubleCoset`,
  `PaperLib.DoubleCoset.doubleCoset_mul_doubleCoset_eq_iUnion_of_rep`,
  `PaperLib.DoubleCoset.doubleCoset_mul_doubleCoset_eq_iUnion_quotient`: pointwise product
  identities and indexed union decompositions of $(S a K)(K b T)$ over a submonoid $K$, together
  with the irredundant quotient decomposition of $(H a K)(K b L)$ indexed by
  $K / (K \cap b L b^{-1})$ for any choice of coset representatives (and via `Quotient.out`).
- `PaperLib.DoubleCoset.doubleCoset_mul_doubleCoset_eq_iff`,
  `PaperLib.DoubleCoset.doubleCoset_mul_doubleCoset_of_conj_le_left`,
  `PaperLib.DoubleCoset.doubleCoset_mul_doubleCoset_of_conj_inv_le_right`,
  `PaperLib.DoubleCoset.doubleCoset_mul_doubleCoset_of_mem_normalizer_left`,
  `PaperLib.DoubleCoset.doubleCoset_mul_doubleCoset_of_mem_normalizer_right`: necessary and
  sufficient single-cell collapse characterization $(H a K)(K b L) = H(a b)L$ and sufficient
  conjugate-subgroup and normalizer conditions.
- `PaperLib.DoubleCoset.doubleCoset_eq_leftCoset_iff`,
  `PaperLib.DoubleCoset.doubleCoset_eq_leftCoset_of_mem_normalizer`,
  `PaperLib.DoubleCoset.doubleCoset_eq_rightCoset_iff`,
  `PaperLib.DoubleCoset.mem_normalizer_iff_doubleCoset_eq_cosets`,
  `PaperLib.DoubleCoset.doubleCoset_eq_leftCoset_iff_mem_normalizer`,
  `PaperLib.DoubleCoset.doubleCoset_eq_rightCoset_iff_mem_normalizer`: characterizations of when
  $H g H$ collapses to the left coset $g H$, the right coset $H g$, or both, including one-sided
  normalizer equivalences when $H$ is finite.
- `PaperLib.DoubleCoset.normalizer_smul_mk`, `PaperLib.DoubleCoset.normalizer_op_smul_mk`,
  `PaperLib.DoubleCoset.normalizerQuotient_mk_smul_mk`,
  `PaperLib.DoubleCoset.normalizerQuotientEmbedding_def`,
  `PaperLib.DoubleCoset.normalizerQuotientEmbedding_mk`,
  `PaperLib.DoubleCoset.mem_range_normalizerQuotientEmbedding_iff`: representative formulas for
  normalizer actions and exact characterization of the image of `normalizerQuotientEmbedding H`
  as the double cosets contained in `Subgroup.normalizer (H : Set G)`.

## References

* [A. Krieg, *Hecke algebras*][krieg1990] (1990), Memoirs of the American Mathematical Society
  87(435), x+158, Ch. I, doi:10.1090/memo/0435, MR1027069.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. I, Sections 2–5,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

double coset, pointwise product, normalizer, coset collapse, Hecke algebra
-/

public section

open DoubleCoset (doubleCoset mem_doubleCoset mem_doubleCoset_self doubleCoset_eq_of_mem
  doubleCoset_mul_subset_mul_doubleCoset doubleCoset_eq_rightCoset_of_mem_normalizer
  mem_normalizer_of_mem_doubleCoset Quotient mk rel_iff eq quotToDoubleCoset
  mem_quotToDoubleCoset_iff out_eq')
open MulOpposite
open scoped Pointwise

namespace PaperLib.DoubleCoset

section Monoid

variable {M B : Type*} [Monoid M] [SetLike B M] [SubmonoidClass B M]

/-- Over a monoid `M` and a submonoid `K`, the pointwise product of the double cosets `S a K` and
`K b T` collapses the adjacent factors of `K` into `S * {a} * K * {b} * T`. -/
theorem doubleCoset_mul_doubleCoset_eq_mul (S T : Set M) (K : B) (a b : M) :
    doubleCoset a S (K : Set M) * doubleCoset b (K : Set M) T =
      S * {a} * (K : Set M) * {b} * T := by
  simp only [doubleCoset]
  calc S * {a} * (K : Set M) * ((K : Set M) * {b} * T)
      = S * {a} * ((K : Set M) * (K : Set M)) * {b} * T := by simp only [mul_assoc]
    _ = S * {a} * (K : Set M) * {b} * T := by rw [coe_mul_coe]

/-- Over a monoid `M` and a submonoid `K`, the pointwise product `(S a K)(K b T)` decomposes as the
union of the `(S, T)`-double cosets of `a * k * b` for `k ∈ K`. -/
theorem doubleCoset_mul_doubleCoset_eq_iUnion (S T : Set M) (K : B) (a b : M) :
    doubleCoset a S (K : Set M) * doubleCoset b (K : Set M) T =
      ⋃ k : K, doubleCoset (a * (k : M) * b) S T := by
  rw [doubleCoset_mul_doubleCoset_eq_mul]
  ext x
  simp only [Set.mem_iUnion, mem_doubleCoset]
  constructor
  · rintro ⟨_, ⟨_, ⟨_, ⟨s, hs, _, rfl, rfl⟩, k, hk, rfl⟩, _, rfl, rfl⟩, t, ht, rfl⟩
    exact ⟨⟨k, hk⟩, s, hs, t, ht, by simp only [mul_assoc]⟩
  · rintro ⟨k, s, hs, t, ht, rfl⟩
    refine ⟨s * a * k * b, ⟨s * a * k, ⟨s * a, ⟨s, hs, a, rfl, rfl⟩, k, k.2, rfl⟩, b, rfl, rfl⟩,
      t, ht, ?_⟩
    simp only [mul_assoc]

/-- Over a monoid `M` and a submonoid `K`, the double coset `S (a * b) T` is contained in the
pointwise product `(S a K)(K b T)`. -/
theorem doubleCoset_mul_subset_doubleCoset_mul_doubleCoset (S T : Set M) (K : B) (a b : M) :
    doubleCoset (a * b) S T ⊆
      doubleCoset a S (K : Set M) * doubleCoset b (K : Set M) T :=
  doubleCoset_mul_subset_mul_doubleCoset S (K : Set M) T (OneMemClass.one_mem K) a b

end Monoid

section Group

variable {G : Type*} [Group G]

private lemma conj_smul_le_iff {H K : Subgroup G} {g : G} :
    MulAut.conj g • K ≤ H ↔ ∀ k ∈ K, g * k * g⁻¹ ∈ H := by
  refine ⟨fun h k hk ↦ h (Subgroup.smul_mem_pointwise_smul k (MulAut.conj g) K hk),
    fun h _ hx ↦ ?_⟩
  rw [Subgroup.mem_smul_pointwise_iff_exists] at hx
  rcases hx with ⟨k, hk, rfl⟩
  exact h k hk

/-- For subgroups `H, K, L` of a group `G` and any choice `r` of coset representatives for the
quotient `K ⧸ (b L b⁻¹).subgroupOf K` satisfying `(r q : K ⧸ (b L b⁻¹).subgroupOf K) = q`, the
pointwise product `(H a K)(K b L)` is the union of the `(H, L)`-double cosets `H (a * r q * b) L` as
`q` ranges over `K ⧸ (b L b⁻¹).subgroupOf K`. -/
theorem doubleCoset_mul_doubleCoset_eq_iUnion_of_rep (H K L : Subgroup G) (a b : G)
    (r : K ⧸ (MulAut.conj b • L).subgroupOf K → K)
    (hr : ∀ q, (r q : K ⧸ (MulAut.conj b • L).subgroupOf K) = q) :
    doubleCoset a (H : Set G) K * doubleCoset b (K : Set G) L =
      ⋃ q : K ⧸ (MulAut.conj b • L).subgroupOf K,
        doubleCoset (a * (r q : G) * b) (H : Set G) L := by
  rw [doubleCoset_mul_doubleCoset_eq_iUnion]
  refine le_antisymm (Set.iUnion_subset fun k ↦ ?_)
    (Set.iUnion_subset fun q ↦ Set.subset_iUnion_of_subset (r q) le_rfl)
  let q : K ⧸ (MulAut.conj b • L).subgroupOf K := k
  refine Set.subset_iUnion_of_subset q (le_of_eq ?_)
  have hrel : (r q)⁻¹ * k ∈ (MulAut.conj b • L).subgroupOf K :=
    QuotientGroup.eq.mp (hr q)
  have hL : b⁻¹ * ((r q : G)⁻¹ * (k : G)) * b ∈ L :=
    (TauCeti.mem_conj_smul _ _ _).mp (Subgroup.mem_subgroupOf.mp hrel)
  apply doubleCoset_eq_of_mem
  rw [mem_doubleCoset]
  refine ⟨1, H.one_mem, b⁻¹ * ((r q : G)⁻¹ * (k : G)) * b, hL, ?_⟩
  group

/-- For subgroups `H, K, L` of a group `G`, the pointwise product `(H a K)(K b L)` is the union of
the `(H, L)`-double cosets `H (a * q.out * b) L` as `q` ranges over the quotient
`K ⧸ (b L b⁻¹).subgroupOf K`. -/
theorem doubleCoset_mul_doubleCoset_eq_iUnion_quotient (H K L : Subgroup G) (a b : G) :
    doubleCoset a (H : Set G) K * doubleCoset b (K : Set G) L =
      ⋃ q : K ⧸ (MulAut.conj b • L).subgroupOf K,
        doubleCoset (a * (q.out : G) * b) (H : Set G) L :=
  doubleCoset_mul_doubleCoset_eq_iUnion_of_rep H K L a b Quotient.out QuotientGroup.out_eq'

/-- The pointwise product `(H a K)(K b L)` equals the single double coset `H (a * b) L` if and only
if `a * k * b ∈ H (a * b) L` for every `k ∈ K`. -/
theorem doubleCoset_mul_doubleCoset_eq_iff (H K L : Subgroup G) (a b : G) :
    doubleCoset a (H : Set G) K * doubleCoset b (K : Set G) L =
      doubleCoset (a * b) (H : Set G) L ↔
      ∀ k ∈ K, a * k * b ∈ doubleCoset (a * b) (H : Set G) L := by
  constructor
  · intro h k hk
    rw [← h]
    exact Set.mul_mem_mul (mem_doubleCoset.mpr ⟨1, H.one_mem, k, hk, by simp only [one_mul]⟩)
      (mem_doubleCoset_self K L b)
  · intro h
    refine Set.Subset.antisymm ?_
      (doubleCoset_mul_subset_doubleCoset_mul_doubleCoset (H : Set G) L K a b)
    rw [doubleCoset_mul_doubleCoset_eq_iUnion]
    exact Set.iUnion_subset fun k ↦ (doubleCoset_eq_of_mem (h k k.2)).le

/-- If `a K a⁻¹ ≤ H`, then `(H a K)(K b L)` collapses to the single double coset `H (a * b) L`. -/
theorem doubleCoset_mul_doubleCoset_of_conj_le_left {H K L : Subgroup G} {a b : G}
    (ha : MulAut.conj a • K ≤ H) :
    doubleCoset a (H : Set G) K * doubleCoset b (K : Set G) L =
      doubleCoset (a * b) (H : Set G) L := by
  rw [doubleCoset_mul_doubleCoset_eq_iff]
  intro k hk
  exact mem_doubleCoset.mpr ⟨a * k * a⁻¹, conj_smul_le_iff.mp ha k hk, 1, L.one_mem, by group⟩

/-- If `b⁻¹ K b ≤ L`, then `(H a K)(K b L)` collapses to the single double coset `H (a * b) L`. -/
theorem doubleCoset_mul_doubleCoset_of_conj_inv_le_right {H K L : Subgroup G} {a b : G}
    (hb : MulAut.conj b⁻¹ • K ≤ L) :
    doubleCoset a (H : Set G) K * doubleCoset b (K : Set G) L =
      doubleCoset (a * b) (H : Set G) L := by
  rw [doubleCoset_mul_doubleCoset_eq_iff]
  intro k hk
  have hbk : b⁻¹ * k * b ∈ L := by
    simpa only [inv_inv] using conj_smul_le_iff.mp hb k hk
  exact mem_doubleCoset.mpr ⟨1, H.one_mem, b⁻¹ * k * b, hbk, by group⟩

/-- If `a` normalizes `H`, then `(H a H)(H b L) = H (a * b) L`. -/
theorem doubleCoset_mul_doubleCoset_of_mem_normalizer_left {H L : Subgroup G} {a b : G}
    (ha : a ∈ Subgroup.normalizer (H : Set G)) :
    doubleCoset a (H : Set G) H * doubleCoset b (H : Set G) L =
      doubleCoset (a * b) (H : Set G) L :=
  doubleCoset_mul_doubleCoset_of_conj_le_left
    (conj_smul_le_iff.mpr fun x hx ↦ (Subgroup.mem_normalizer_iff.mp ha x).mp hx)

/-- If `b` normalizes `K`, then `(H a K)(K b K) = H (a * b) K`. -/
theorem doubleCoset_mul_doubleCoset_of_mem_normalizer_right {H K : Subgroup G} {a b : G}
    (hb : b ∈ Subgroup.normalizer (K : Set G)) :
    doubleCoset a (H : Set G) K * doubleCoset b (K : Set G) K =
      doubleCoset (a * b) (H : Set G) K :=
  doubleCoset_mul_doubleCoset_of_conj_inv_le_right
    (conj_smul_le_iff.mpr fun x hx ↦ by
      simpa only [inv_inv] using (Subgroup.mem_normalizer_iff''.mp hb x).mp hx)

/-- The double coset `H g H` equals the single left coset `g H` if and only if `g⁻¹ H g ≤ H`. -/
theorem doubleCoset_eq_leftCoset_iff (H : Subgroup G) (g : G) :
    doubleCoset g (H : Set G) H = g • (H : Set G) ↔ MulAut.conj g⁻¹ • H ≤ H := by
  rw [conj_smul_le_iff]
  constructor
  · intro h x hx
    have hxg : x * g ∈ g • (H : Set G) := by
      rw [← h]
      exact mem_doubleCoset.mpr ⟨x, hx, 1, H.one_mem, by simp only [mul_one]⟩
    simpa only [mem_leftCoset_iff, SetLike.mem_coe, inv_inv, mul_assoc] using hxg
  · intro h
    ext x
    rw [mem_doubleCoset, mem_leftCoset_iff]
    refine ⟨?_, fun hx ↦ ⟨1, H.one_mem, g⁻¹ * x, hx, by group⟩⟩
    rintro ⟨a, ha, b, hb, rfl⟩
    have ha' : g⁻¹ * a * g ∈ H := by simpa only [inv_inv] using h a ha
    simpa only [SetLike.mem_coe, mul_assoc] using H.mul_mem ha' hb

/-- If `g` normalizes `H`, then the double coset `H g H` equals the single left coset `g H`. -/
theorem doubleCoset_eq_leftCoset_of_mem_normalizer {H : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (H : Set G)) :
    doubleCoset g (H : Set G) H = g • (H : Set G) :=
  (doubleCoset_eq_leftCoset_iff H g).mpr
    (conj_smul_le_iff.mpr fun x hx ↦ by
      simpa only [inv_inv] using (Subgroup.mem_normalizer_iff''.mp hg x).mp hx)

/-- The double coset `H g H` equals the single right coset `H g` if and only if `g H g⁻¹ ≤ H`. -/
theorem doubleCoset_eq_rightCoset_iff (H : Subgroup G) (g : G) :
    doubleCoset g (H : Set G) H = op g • (H : Set G) ↔ MulAut.conj g • H ≤ H := by
  rw [conj_smul_le_iff]
  constructor
  · intro h x hx
    have hgx : g * x ∈ op g • (H : Set G) := by
      rw [← h]
      exact mem_doubleCoset.mpr ⟨1, H.one_mem, x, hx, by simp only [one_mul]⟩
    simpa only [mem_rightCoset_iff, SetLike.mem_coe, mul_assoc] using hgx
  · intro h
    ext x
    rw [mem_doubleCoset, mem_rightCoset_iff]
    refine ⟨?_, fun hx ↦ ⟨x * g⁻¹, hx, 1, H.one_mem, by simp only [inv_mul_cancel_right, mul_one]⟩⟩
    rintro ⟨a, ha, b, hb, rfl⟩
    simpa only [SetLike.mem_coe, mul_assoc] using H.mul_mem ha (h b hb)

/-- An element `g` normalizes `H` if and only if the double coset `H g H` collapses to both the left
coset `g H` and the right coset `H g`. -/
theorem mem_normalizer_iff_doubleCoset_eq_cosets (H : Subgroup G) (g : G) :
    g ∈ Subgroup.normalizer (H : Set G) ↔
      doubleCoset g (H : Set G) H = g • (H : Set G) ∧
        doubleCoset g (H : Set G) H = op g • (H : Set G) := by
  refine ⟨fun hg ↦ ⟨doubleCoset_eq_leftCoset_of_mem_normalizer hg,
      doubleCoset_eq_rightCoset_of_mem_normalizer hg⟩, fun ⟨hl, hr⟩ x ↦ ?_⟩
  rw [doubleCoset_eq_leftCoset_iff, conj_smul_le_iff] at hl
  rw [doubleCoset_eq_rightCoset_iff, conj_smul_le_iff] at hr
  refine ⟨hr x, fun hx ↦ ?_⟩
  simpa only [SetLike.mem_coe, inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
    using hl (g * x * g⁻¹) hx

/-- For a finite subgroup `H`, the double coset `H g H` equals the left coset `g H` if and only if
`g` normalizes `H`. -/
theorem doubleCoset_eq_leftCoset_iff_mem_normalizer {H : Subgroup G} [Finite H] (g : G) :
    doubleCoset g (H : Set G) H = g • (H : Set G) ↔ g ∈ Subgroup.normalizer (H : Set G) := by
  refine ⟨fun h ↦ ?_, doubleCoset_eq_leftCoset_of_mem_normalizer⟩
  rw [doubleCoset_eq_leftCoset_iff, conj_smul_le_iff] at h
  have hinv : g⁻¹ ∈ Subgroup.normalizer (H : Set G) := Subgroup.mem_normalizer_fintype h
  simpa only [inv_mem_iff] using hinv

/-- For a finite subgroup `H`, the double coset `H g H` equals the right coset `H g` if and only if
`g` normalizes `H`. -/
theorem doubleCoset_eq_rightCoset_iff_mem_normalizer {H : Subgroup G} [Finite H] (g : G) :
    doubleCoset g (H : Set G) H = op g • (H : Set G) ↔ g ∈ Subgroup.normalizer (H : Set G) := by
  refine ⟨fun h ↦ ?_, doubleCoset_eq_rightCoset_of_mem_normalizer⟩
  rw [doubleCoset_eq_rightCoset_iff, conj_smul_le_iff] at h
  exact Subgroup.mem_normalizer_fintype h

/-- The normalizer `N_G(H)` acts on the left of the double-coset quotient `H \ G / K` by left
multiplication on representatives (scoped in `PaperLib.DoubleCoset`). -/
scoped instance instMulActionNormalizerLeft (H K : Subgroup G) :
    MulAction ↥(Subgroup.normalizer (H : Set G)) (Quotient (H : Set G) K) where
  smul n := _root_.Quotient.map' (fun x ↦ (n : G) * x) fun x y hxy ↦ by
    rw [rel_iff] at hxy ⊢
    obtain ⟨h, hh, k, hk, rfl⟩ := hxy
    refine ⟨(n : G) * h * (n : G)⁻¹, (Subgroup.mem_normalizer_iff.mp n.2 h).mp hh, k, hk, ?_⟩
    group
  one_smul q := q.inductionOn' fun x ↦ by
    change mk H K ((1 : G) * x) = mk H K x
    rw [one_mul]
  mul_smul m n q := q.inductionOn' fun x ↦ by
    change mk H K (((m : G) * (n : G)) * x) = mk H K ((m : G) * ((n : G) * x))
    rw [mul_assoc]

/-- Left scalar multiplication by an element `n ∈ N_G(H)` on `H \ G / K` multiplies the
representative on the left by `n`. -/
@[scoped simp]
theorem normalizer_smul_mk (H K : Subgroup G)
    (n : Subgroup.normalizer (H : Set G)) (g : G) :
    n • mk H K g = mk H K ((n : G) * g) :=
  (rfl)

/-- The opposite group `N_G(K)ᵐᵒᵖ` of the normalizer of `K` acts on `H \ G / K` by right
multiplication on representatives (scoped in `PaperLib.DoubleCoset`). -/
scoped instance instMulActionNormalizerRightOp (H K : Subgroup G) :
    MulAction (↥(Subgroup.normalizer (K : Set G)))ᵐᵒᵖ (Quotient (H : Set G) K) where
  smul m := _root_.Quotient.map' (fun x ↦ x * ((unop m : Subgroup.normalizer (K : Set G)) : G))
    fun x y hxy ↦ by
      rw [rel_iff] at hxy ⊢
      obtain ⟨h, hh, k, hk, rfl⟩ := hxy
      refine ⟨h, hh, ((unop m : Subgroup.normalizer (K : Set G)) : G)⁻¹ * k *
        ((unop m : Subgroup.normalizer (K : Set G)) : G),
        (Subgroup.mem_normalizer_iff''.mp (unop m).2 k).mp hk, ?_⟩
      group
  one_smul q := q.inductionOn' fun x ↦ by
    change mk H K (x * (1 : G)) = mk H K x
    rw [mul_one]
  mul_smul m n q := q.inductionOn' fun x ↦ by
    change mk H K (x * (((unop n : Subgroup.normalizer (K : Set G)) : G) *
      ((unop m : Subgroup.normalizer (K : Set G)) : G))) =
      mk H K ((x * ((unop n : Subgroup.normalizer (K : Set G)) : G)) *
        ((unop m : Subgroup.normalizer (K : Set G)) : G))
    rw [mul_assoc]

/-- Right scalar multiplication by `op m` for `m ∈ N_G(K)` on `H \ G / K` multiplies the
representative on the right by `m`. -/
@[scoped simp]
theorem normalizer_op_smul_mk (H K : Subgroup G)
    (m : Subgroup.normalizer (K : Set G)) (g : G) :
    op m • mk H K g = mk H K (g * (m : G)) :=
  (rfl)

/-- The left action of `N_G(H)` and the right action of `N_G(K)ᵐᵒᵖ` on `H \ G / K` commute
(scoped in `PaperLib.DoubleCoset`). -/
scoped instance instSMulCommClassNormalizer (H K : Subgroup G) :
    SMulCommClass ↥(Subgroup.normalizer (H : Set G))
      (↥(Subgroup.normalizer (K : Set G)))ᵐᵒᵖ (Quotient (H : Set G) K) where
  smul_comm n m q := q.inductionOn' fun x ↦ by
    rcases m with ⟨m⟩
    change n • (op m • mk H K x) = op m • (n • mk H K x)
    simp only [normalizer_smul_mk, normalizer_op_smul_mk, mul_assoc]

/-- Since `H` acts trivially on the left of `H \ G / K`, the left action of `N_G(H)` descends to the
normalizer quotient `N_G(H) ⧸ H` (scoped in `PaperLib.DoubleCoset`). -/
scoped instance instMulActionNormalizerQuotientLeft (H K : Subgroup G) :
    MulAction (↥(Subgroup.normalizer (H : Set G)) ⧸
      H.subgroupOf (Subgroup.normalizer (H : Set G))) (Quotient (H : Set G) K) where
  smul w q := _root_.Quotient.liftOn' w (fun n ↦ n • q) fun a b hab ↦ by
    induction q using _root_.Quotient.inductionOn' with
    | h x =>
      change mk H K ((a : G) * x) = mk H K ((b : G) * x)
      have hab' : (a⁻¹ * b : Subgroup.normalizer (H : Set G)) ∈
          H.subgroupOf (Subgroup.normalizer (H : Set G)) :=
        QuotientGroup.leftRel_apply.mp hab
      have hH : (b : G) * (a : G)⁻¹ ∈ H := by
        have h1 : (a : G)⁻¹ * (b : G) ∈ H := Subgroup.mem_subgroupOf.mp hab'
        simpa only [mul_assoc, mul_inv_cancel, mul_one] using
          (Subgroup.mem_normalizer_iff.mp b.2 ((a : G)⁻¹ * (b : G))).mp h1
      rw [eq]
      refine ⟨(b : G) * (a : G)⁻¹, hH, 1, K.one_mem, ?_⟩
      group
  one_smul q := one_smul (↥(Subgroup.normalizer (H : Set G))) q
  mul_smul u v q := by
    induction u using QuotientGroup.induction_on with
    | H a =>
      induction v using QuotientGroup.induction_on with
      | H b =>
        exact mul_smul a b q

/-- Scalar multiplication on `H \ G / K` by the class of `n ∈ N_G(H)` in `N_G(H) ⧸ H` multiplies the
representative on the left by `n`. -/
@[scoped simp]
theorem normalizerQuotient_mk_smul_mk (H K : Subgroup G)
    (n : Subgroup.normalizer (H : Set G)) (g : G) :
    (n : ↥(Subgroup.normalizer (H : Set G)) ⧸
      H.subgroupOf (Subgroup.normalizer (H : Set G))) • mk H K g =
      mk H K ((n : G) * g) :=
  (rfl)

/-- Acting on the identity double coset `mk H H 1` embeds the normalizer quotient `N_G(H) ⧸ H`
injectively into `H \ G / H`. -/
def normalizerQuotientEmbedding (H : Subgroup G) :
    (↥(Subgroup.normalizer (H : Set G)) ⧸
      H.subgroupOf (Subgroup.normalizer (H : Set G))) ↪ Quotient (H : Set G) H where
  toFun w := w • mk H H 1
  inj' u v huv := by
    induction u using QuotientGroup.induction_on with
    | H a =>
      induction v using QuotientGroup.induction_on with
      | H b =>
        simp only [normalizerQuotient_mk_smul_mk, mul_one] at huv
        rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
        obtain ⟨h, hh, k, hk, hbk⟩ := eq.mp huv
        have hinv : (a : G)⁻¹ * h * (a : G) ∈ H :=
          (Subgroup.mem_normalizer_iff''.mp a.2 h).mp hh
        have hrw : (a : G)⁻¹ * (b : G) = ((a : G)⁻¹ * h * (a : G)) * k := by
          rw [hbk]
          group
        exact hrw ▸ H.mul_mem hinv hk

/-- Definitional evaluation of `normalizerQuotientEmbedding` as the orbit map `w ↦ w • mk H H 1`. -/
theorem normalizerQuotientEmbedding_def (H : Subgroup G)
    (w : ↥(Subgroup.normalizer (H : Set G)) ⧸
      H.subgroupOf (Subgroup.normalizer (H : Set G))) :
    normalizerQuotientEmbedding H w = w • mk H H 1 :=
  (rfl)

/-- On the quotient class of `n ∈ N_G(H)`, `normalizerQuotientEmbedding H` evaluates to the double
coset `mk H H n`. -/
@[simp, grind =]
theorem normalizerQuotientEmbedding_mk (H : Subgroup G)
    (n : Subgroup.normalizer (H : Set G)) :
    normalizerQuotientEmbedding H
      (n : ↥(Subgroup.normalizer (H : Set G)) ⧸
        H.subgroupOf (Subgroup.normalizer (H : Set G))) =
      mk H H (n : G) := by
  simp only [normalizerQuotientEmbedding_def, normalizerQuotient_mk_smul_mk, mul_one]

/-- A double coset `q ∈ H \ G / H` lies in the range of `normalizerQuotientEmbedding H` if and only
if its underlying subset `quotToDoubleCoset H H q` is contained in `N_G(H)`. -/
theorem mem_range_normalizerQuotientEmbedding_iff (H : Subgroup G)
    (q : Quotient (H : Set G) H) :
    q ∈ Set.range (normalizerQuotientEmbedding H) ↔
      quotToDoubleCoset H H q ⊆ (Subgroup.normalizer (H : Set G) : Set G) := by
  constructor
  · rintro ⟨w, rfl⟩
    induction w using QuotientGroup.induction_on with
    | H n =>
      intro x hx
      rw [normalizerQuotientEmbedding_mk] at hx
      have hmk : mk H H x = mk H H (n : G) := (mem_quotToDoubleCoset_iff _ x).mp hx
      have hmem : x ∈ doubleCoset (n : G) (H : Set G) H :=
        (TauCeti.doubleCosetMk_eq_mk_iff_mem H H (n : G) x).mp hmk
      exact mem_normalizer_of_mem_doubleCoset n.2 hmem
  · intro hsub
    have hout : q.out ∈ Subgroup.normalizer (H : Set G) :=
      hsub (mem_doubleCoset_self H H q.out)
    let n : Subgroup.normalizer (H : Set G) := ⟨q.out, hout⟩
    refine ⟨(n : ↥(Subgroup.normalizer (H : Set G)) ⧸
      H.subgroupOf (Subgroup.normalizer (H : Set G))), ?_⟩
    rw [normalizerQuotientEmbedding_mk]
    exact out_eq' q

end Group

section Witness

-- Nontriviality and sharpness check for `normalizerQuotientEmbedding`: for `H = ⟨swap 0 1⟩` in
-- `Equiv.Perm (Fin 3)`, `mk H H 1` lies in the range whereas `mk H H (Equiv.swap 1 2)` does not.
example :
    let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.closure {Equiv.swap 0 1}
    Nontrivial (Quotient (H : Set (Equiv.Perm (Fin 3))) H) ∧
      mk H H 1 ∈ Set.range (normalizerQuotientEmbedding H) ∧
      mk H H (Equiv.swap 1 2) ∉ Set.range (normalizerQuotientEmbedding H) := by
  intro H
  have hswap01 : Equiv.swap (0 : Fin 3) 1 ∈ H := Subgroup.subset_closure rfl
  have hfix2 : ∀ σ ∈ H, σ 2 = 2 := by
    intro σ hσ
    refine Subgroup.closure_induction (fun x hx ↦ ?_) rfl (fun _ _ _ _ hx hy ↦ ?_)
      (fun _ _ hx ↦ ?_) hσ
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      decide
    · simp only [Equiv.Perm.mul_apply, hy, hx]
    · exact Equiv.Perm.inv_eq_iff_eq.mpr hx.symm
  have hnotMem : Equiv.swap (1 : Fin 3) 2 ∉ H := fun h ↦ by
    have h2 := hfix2 _ h
    revert h2
    decide
  have hne : mk H H (Equiv.swap (1 : Fin 3) 2) ≠ mk H H 1 :=
    fun h ↦ hnotMem ((TauCeti.doubleCosetMk_eq_mk_one_iff_mem H _).mp h)
  refine ⟨⟨mk H H (Equiv.swap 1 2), mk H H 1, hne⟩, ?_, ?_⟩
  · exact ⟨1, by rw [normalizerQuotientEmbedding_def, one_smul]⟩
  · rw [mem_range_normalizerQuotientEmbedding_iff]
    intro hsub
    have hmem : Equiv.swap (1 : Fin 3) 2 ∈ quotToDoubleCoset H H (mk H H (Equiv.swap 1 2)) :=
      (mem_quotToDoubleCoset_iff _ _).mpr rfl
    have hnorm : Equiv.swap (1 : Fin 3) 2 ∈ Subgroup.normalizer (H : Set (Equiv.Perm (Fin 3))) :=
      hsub hmem
    have hconj : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ ∈ H :=
      (Subgroup.mem_normalizer_iff.mp hnorm (Equiv.swap 0 1)).mp hswap01
    have h2 := hfix2 _ hconj
    revert h2
    decide

end Witness

end PaperLib.DoubleCoset
