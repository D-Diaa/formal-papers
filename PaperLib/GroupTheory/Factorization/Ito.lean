module

public import PaperLib.GroupTheory.Factorization.Factorizer
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Logic.Equiv.Fin.Rotate

import Mathlib.GroupTheory.Perm.Fin

/-!
# Commutator Calculus and Itô's Theorem on Products of Abelian Subgroups

This module develops commutator calculus, centralizer and center decompositions, and Itô's theorem
(1955) for groups factorized as a product of two subgroups (`G = A B` and local factorizations
`H = A B`), without any finiteness hypotheses:

1. **Normality of mutual commutators and derived subgroup decomposition**: for any global
   factorization `G = A B`, the mutual commutator subgroup `⁅A, B⁆` is normal in `G` and the
   derived subgroup decomposes as `_root_.commutator G = ⁅A, A⁆ ⊔ ⁅B, B⁆ ⊔ ⁅A, B⁆` (collapsing to
   `_root_.commutator G = ⁅A, B⁆` when `A` and `B` are abelian), together with local counterparts
   for `H = A B`.
2. **Center containment and local factorization of the center**: centralizer trace identities
   `centralizer A ⊓ B = center G ⊓ B` and `A ⊓ centralizer B = A ⊓ center G`, central containment
   `A ⊓ B ≤ center G`, local factorization of `center G` by `(A ⊓ center G, B ⊓ center G)`, fixed
   factorizer `(A ⊔ center G) ⊓ (B ⊔ center G) = center G`, and Itô's normal-core non-triviality
   criterion when `center G ≠ ⊥`.
3. **Itô's cross-commutator conjugation identities and metabelianity theorem**: elementwise
   conjugation formulas reducing shifted cross-commutators, pairwise commutativity of generators
   `⁅a₁, b₁⁆` and `⁅a₂, b₂⁆`, commutativity of `⁅A, B⁆` and `_root_.commutator G`, vanishing of
   the second derived subgroup `Subgroup.derivedSeries G 2 = ⊥`, and `Group.IsSolvable G`, in both
   global and local forms.
4. **Examples and sharpness**: a non-abelian centerless metabelian product of two cyclic subgroups
   in `Equiv.Perm (Fin 3)`, and a sharpness example in `Equiv.Perm (Fin 4)` factorized by a
   metabelian subgroup and a cyclic subgroup whose derived subgroup is non-abelian
   (`Subgroup.derivedSeries (Equiv.Perm (Fin 4)) 2 ≠ ⊥`).

## Main declarations

- **Commutator normality and derived decomposition**:
  `Subgroup.IsFactorization.normal_commutator`,
  `Subgroup.IsFactorization.commutator_eq_sup`,
  `Subgroup.IsFactorization.commutator_eq_commutator_factors`,
  `Subgroup.IsLocalFactorization.normal_commutator_subgroupOf`,
  `Subgroup.IsLocalFactorization.commutator_subgroup_eq_sup`,
  `Subgroup.IsLocalFactorization.commutator_subgroup_eq_commutator_factors`.
- **Centralizer traces, center factorization, and normal cores**:
  `Subgroup.IsFactorization.centralizer_left_inf_right`,
  `Subgroup.IsFactorization.left_inf_centralizer_right`,
  `Subgroup.IsFactorization.inf_le_center`,
  `Subgroup.IsFactorization.isLocalFactorization_center`,
  `Subgroup.IsFactorization.center_eq_sup_inf_center`,
  `Subgroup.IsFactorization.factorizer_center`,
  `Subgroup.IsFactorization.sup_center_inf_sup_center`,
  `Subgroup.IsFactorization.normalCore_ne_bot_of_center_ne_bot`.
- **Itô's conjugation identities and metabelianity theorem**:
  `Subgroup.conj_commutatorElement_of_inv_mul_eq_swap`,
  `Subgroup.conj_commutatorElement_of_inv_mul_eq_prod`,
  `Subgroup.IsFactorization.commute_commutatorElement`,
  `Subgroup.IsFactorization.isMulCommutative_commutator_factors`,
  `Subgroup.IsFactorization.commutator_factors_commutator_eq_bot`,
  `Subgroup.IsFactorization.isMulCommutative_commutator`,
  `Subgroup.IsFactorization.derivedSeries_two_eq_bot`,
  `Subgroup.IsFactorization.isSolvable`,
  `Subgroup.IsLocalFactorization.isMulCommutative_commutator_factors`,
  `Subgroup.IsLocalFactorization.commutator_factors_commutator_eq_bot`,
  `Subgroup.IsLocalFactorization.isMulCommutative_commutator_subgroup`,
  `Subgroup.IsLocalFactorization.isMulCommutative_commutator`,
  `Subgroup.IsLocalFactorization.derivedSeries_two_eq_bot`,
  `Subgroup.IsLocalFactorization.isSolvable`.
-/

public section

open scoped Pointwise commutatorElement

namespace Subgroup

private theorem isMulCommutative_subgroupOf {G : Type*} [Group G] (A H : Subgroup G)
    [IsMulCommutative A] : IsMulCommutative (A.subgroupOf H) :=
  ⟨⟨fun x y ↦ Subtype.ext <| Subtype.ext <|
    setLike_mul_comm (mem_subgroupOf.mp x.2) (mem_subgroupOf.mp y.2)⟩⟩

/-! ### 1. Normality of Mutual Commutators and Derived Subgroup Decomposition -/

section CommutatorDecomposition

variable {G : Type*} [Group G]

/-- In any global factorization `G = A B`, the mutual commutator subgroup `⁅A, B⁆` is normal in
`G`. -/
theorem IsFactorization.normal_commutator {A B : Subgroup G} (h : A.IsFactorization B) :
    (⁅A, B⁆ : Subgroup G).Normal := by
  rw [← normalizer_eq_top_iff, eq_top_iff, ← h.sup_eq_top]
  exact sup_le (normalizer_commutator_ge_left A B) (normalizer_commutator_ge_right A B)

/-- **Derived subgroup decomposition**: in any global factorization `G = A B` (with no
commutativity or finiteness assumptions), the derived subgroup of `G` equals
`⁅A, A⁆ ⊔ ⁅B, B⁆ ⊔ ⁅A, B⁆`. -/
theorem IsFactorization.commutator_eq_sup {A B : Subgroup G} (h : A.IsFactorization B) :
    _root_.commutator G = ⁅A, A⁆ ⊔ ⁅B, B⁆ ⊔ ⁅A, B⁆ := by
  refine le_antisymm ?_
    (sup_le (sup_le (commutator_mono le_top le_top) (commutator_mono le_top le_top))
      (commutator_mono le_top le_top))
  have hN : (⁅A, B⁆ : Subgroup G).Normal := h.normal_commutator
  let π := QuotientGroup.mk' (⁅A, B⁆ : Subgroup G)
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hAB : ⁅A.map π, B.map π⁆ = ⊥ := by
    rw [← map_commutator, QuotientGroup.map_mk'_self]
  have hBA : ⁅B.map π, A.map π⁆ = ⊥ := (commutator_comm (B.map π) (A.map π)).trans hAB
  have htop : A.map π ⊔ B.map π = ⊤ := (h.quotient ⁅A, B⁆).sup_eq_top
  have hAnorm : (A.map π).Normal := by
    rw [← normalizer_eq_top_iff, eq_top_iff, ← htop]
    exact sup_le le_normalizer
      ((commutator_eq_bot_iff_le_centralizer.mp hBA).trans (centralizer_le_normalizer _))
  have hBnorm : (B.map π).Normal := by
    rw [← normalizer_eq_top_iff, eq_top_iff, ← htop]
    exact sup_le ((commutator_eq_bot_iff_le_centralizer.mp hAB).trans
      (centralizer_le_normalizer _)) le_normalizer
  have hQ : _root_.commutator (G ⧸ (⁅A, B⁆ : Subgroup G)) = (⁅A, A⁆ ⊔ ⁅B, B⁆).map π := by
    rw [_root_.commutator_def, ← htop, commutator_sup_left, commutator_sup_right,
      commutator_sup_right, hAB, hBA, sup_bot_eq, bot_sup_eq, map_sup, map_commutator,
      map_commutator]
  have hle : _root_.commutator G ≤ ((⁅A, A⁆ ⊔ ⁅B, B⁆).map π).comap π := by
    rw [← map_le_iff_le_comap, map_commutator_of_surjective hπ, hQ]
  rwa [comap_map_eq, QuotientGroup.ker_mk'] at hle

/-- If `G = A B` with both `A` and `B` abelian, then the derived subgroup of `G` equals the mutual
commutator subgroup `⁅A, B⁆`. -/
theorem IsFactorization.commutator_eq_commutator_factors {A B : Subgroup G}
    (h : A.IsFactorization B) [IsMulCommutative A] [IsMulCommutative B] :
    _root_.commutator G = ⁅A, B⁆ := by
  rw [h.commutator_eq_sup, (commutator_self_eq_bot_iff (H := A)).mpr inferInstance,
    (commutator_self_eq_bot_iff (H := B)).mpr inferInstance, bot_sup_eq, bot_sup_eq]

/-- In any local factorization `H = A B`, the mutual commutator `⁅A, B⁆` restricted to `H` is
normal in `H`. -/
theorem IsLocalFactorization.normal_commutator_subgroupOf {A B H : Subgroup G}
    (h : A.IsLocalFactorization B H) :
    (⁅A, B⁆.subgroupOf H).Normal := by
  rw [← h.sup_eq]
  infer_instance

/-- **Local derived subgroup decomposition**: if `A` and `B` locally factor `H ≤ G`, then
`⁅H, H⁆ = ⁅A, A⁆ ⊔ ⁅B, B⁆ ⊔ ⁅A, B⁆`. -/
theorem IsLocalFactorization.commutator_subgroup_eq_sup {A B H : Subgroup G}
    (h : A.IsLocalFactorization B H) :
    ⁅H, H⁆ = ⁅A, A⁆ ⊔ ⁅B, B⁆ ⊔ ⁅A, B⁆ := by
  have hmap := congrArg (map H.subtype) h.isFactorization_subgroupOf.commutator_eq_sup
  simpa only [H.map_subtype_commutator, map_sup, map_commutator,
    map_subgroupOf_eq_of_le h.left_le, map_subgroupOf_eq_of_le h.right_le] using hmap

/-- If abelian subgroups `A` and `B` locally factor `H ≤ G`, then `⁅H, H⁆ = ⁅A, B⁆`. -/
theorem IsLocalFactorization.commutator_subgroup_eq_commutator_factors {A B H : Subgroup G}
    (h : A.IsLocalFactorization B H) [IsMulCommutative A] [IsMulCommutative B] :
    ⁅H, H⁆ = ⁅A, B⁆ := by
  rw [h.commutator_subgroup_eq_sup, (commutator_self_eq_bot_iff (H := A)).mpr inferInstance,
    (commutator_self_eq_bot_iff (H := B)).mpr inferInstance, bot_sup_eq, bot_sup_eq]

end CommutatorDecomposition

/-! ### 2. Center Containment and Factorization of the Center -/

section CenterFactorization

variable {G : Type*} [Group G]

/-- In a global factorization `G = A B` with `B` abelian, elements of `B` that centralize `A` are
central in `G`: `centralizer A ⊓ B = center G ⊓ B`. -/
theorem IsFactorization.centralizer_left_inf_right {A B : Subgroup G}
    (h : A.IsFactorization B) [IsMulCommutative B] :
    centralizer (A : Set G) ⊓ B = center G ⊓ B := by
  refine le_antisymm (fun b ⟨hbA, hbB⟩ ↦ ⟨?_, hbB⟩)
    (inf_le_inf_right B (center_le_centralizer (A : Set G)))
  have htop : centralizer ({b} : Set G) = ⊤ := by
    rw [eq_top_iff, ← h.sup_eq_top]
    refine sup_le (fun a ha ↦ ?_) (fun b' hb' ↦ ?_)
    · exact mem_centralizer_singleton_iff.mpr (hbA a ha)
    · exact mem_centralizer_singleton_iff.mpr (setLike_mul_comm hb' hbB)
  exact (centralizer_eq_top_iff_subset.mp htop) (Set.mem_singleton b)

/-- In a global factorization `G = A B` with `A` abelian, elements of `A` that centralize `B` are
central in `G`: `A ⊓ centralizer B = A ⊓ center G`. -/
theorem IsFactorization.left_inf_centralizer_right {A B : Subgroup G}
    (h : A.IsFactorization B) [IsMulCommutative A] :
    A ⊓ centralizer (B : Set G) = A ⊓ center G := by
  rw [inf_comm, h.symm.centralizer_left_inf_right, inf_comm]

/-- In a global factorization `G = A B` into two abelian subgroups, the intersection `A ⊓ B` lies
in the center of `G`. -/
theorem IsFactorization.inf_le_center {A B : Subgroup G}
    (h : A.IsFactorization B) [IsMulCommutative A] [IsMulCommutative B] :
    A ⊓ B ≤ center G :=
  calc A ⊓ B
      ≤ centralizer (A : Set G) ⊓ B := inf_le_inf_right B (le_centralizer A)
    _ = center G ⊓ B := h.centralizer_left_inf_right
    _ ≤ center G := inf_le_left

/-- If `G = A B` with `A` and `B` abelian, then `A ⊓ center G` and `B ⊓ center G` locally factor
`center G`. -/
theorem IsFactorization.isLocalFactorization_center {A B : Subgroup G}
    (h : A.IsFactorization B) [IsMulCommutative A] [IsMulCommutative B] :
    (A ⊓ center G).IsLocalFactorization (B ⊓ center G) (center G) := by
  refine isLocalFactorization_iff.mpr ⟨inf_le_right, inf_le_right,
    Set.Subset.antisymm (mul_subset inf_le_right inf_le_right) fun z hz ↦ ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := h.exists_mul_eq z
  have hbA : b ∈ centralizer (A : Set G) := by
    refine mem_centralizer_iff.mpr fun x hx ↦ mul_left_cancel (a := a) ?_
    calc a * (x * b)
        = (a * x) * b := (mul_assoc a x b).symm
      _ = (x * a) * b := by rw [setLike_mul_comm ha hx]
      _ = x * z := by rw [mul_assoc, hab]
      _ = z * x := mem_center_iff.mp hz x
      _ = a * (b * x) := by rw [← hab, mul_assoc]
  have hbZ : b ∈ center G := by
    have hmem : b ∈ centralizer (A : Set G) ⊓ B := ⟨hbA, hb⟩
    rw [h.centralizer_left_inf_right] at hmem
    exact hmem.1
  have haZ : a ∈ center G := by
    have ha_eq : a = z * b⁻¹ := eq_mul_inv_of_mul_eq hab
    exact ha_eq ▸ (center G).mul_mem hz ((center G).inv_mem hbZ)
  exact ⟨a, ⟨ha, haZ⟩, b, ⟨hb, hbZ⟩, hab⟩

/-- If `G = A B` with `A` and `B` abelian, then `center G = (A ⊓ center G) ⊔ (B ⊓ center G)`. -/
theorem IsFactorization.center_eq_sup_inf_center {A B : Subgroup G}
    (h : A.IsFactorization B) [IsMulCommutative A] [IsMulCommutative B] :
    center G = (A ⊓ center G) ⊔ (B ⊓ center G) :=
  h.isLocalFactorization_center.sup_eq.symm

/-- If `G = A B` with `A` and `B` abelian, then the factorizer of `center G` equals `center G`:
`factorizer A B (center G) = center G`. -/
theorem IsFactorization.factorizer_center {A B : Subgroup G}
    (h : A.IsFactorization B) [IsMulCommutative A] [IsMulCommutative B] :
    factorizer A B (center G) = center G :=
  h.factorizer_eq_self_iff.mpr ⟨h.isLocalFactorization_center, h.inf_le_center⟩

/-- If `G = A B` with `A` and `B` abelian, then `(A ⊔ center G) ⊓ (B ⊔ center G) = center G`. -/
theorem IsFactorization.sup_center_inf_sup_center {A B : Subgroup G}
    (h : A.IsFactorization B) [IsMulCommutative A] [IsMulCommutative B] :
    (A ⊔ center G) ⊓ (B ⊔ center G) = center G :=
  (factorizer_def A B (center G)).symm.trans h.factorizer_center

/-- **Itô's normal-core consequence**: if `G = A B` with `A` and `B` abelian and `center G ≠ ⊥`,
then at least one of `A` or `B` has nontrivial normal core in `G`. -/
theorem IsFactorization.normalCore_ne_bot_of_center_ne_bot {A B : Subgroup G}
    (h : A.IsFactorization B) [IsMulCommutative A] [IsMulCommutative B]
    (hz : center G ≠ ⊥) :
    A.normalCore ≠ ⊥ ∨ B.normalCore ≠ ⊥ := by
  by_contra! hbot
  rcases hbot with ⟨hA, hB⟩
  have hAZ_norm : (A ⊓ center G).Normal := normal_of_le_center inf_le_right
  have hBZ_norm : (B ⊓ center G).Normal := normal_of_le_center inf_le_right
  have hAZ : A ⊓ center G = ⊥ :=
    le_bot_iff.mp (hA ▸ normal_le_normalCore.mpr (inf_le_left : A ⊓ center G ≤ A))
  have hBZ : B ⊓ center G = ⊥ :=
    le_bot_iff.mp (hB ▸ normal_le_normalCore.mpr (inf_le_left : B ⊓ center G ≤ B))
  refine hz ?_
  rw [h.center_eq_sup_inf_center, hAZ, hBZ, bot_sup_eq]

end CenterFactorization

/-! ### 3. Itô's Cross-Commutator Conjugation Identities -/

section ConjugationIdentities

variable {G : Type*} [Group G]

/-- **Itô's first cross-commutator conjugation identity**: if `A ≤ G` is abelian and
`a₁, a₂, a₄ ∈ A` satisfy `a₂⁻¹ * b₁ = b₄ * a₄`, then `a₂⁻¹ * ⁅a₁, b₁⁆ * a₂ = ⁅a₁, b₄⁆`. -/
theorem conj_commutatorElement_of_inv_mul_eq_swap {A : Subgroup G} [IsMulCommutative A]
    {a₁ a₂ a₄ b₁ b₄ : G} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha₄ : a₄ ∈ A)
    (hswap : a₂⁻¹ * b₁ = b₄ * a₄) :
    a₂⁻¹ * ⁅a₁, b₁⁆ * a₂ = ⁅a₁, b₄⁆ := by
  have hc₁ : a₂⁻¹ * a₁ = a₁ * a₂⁻¹ := setLike_mul_comm (A.inv_mem ha₂) ha₁
  have hc₂ : a₄ * a₁⁻¹ = a₁⁻¹ * a₄ := setLike_mul_comm ha₄ (A.inv_mem ha₁)
  have hinv : b₁⁻¹ * a₂ = a₄⁻¹ * b₄⁻¹ := by
    simpa only [mul_inv_rev, inv_inv] using congrArg Inv.inv hswap
  calc a₂⁻¹ * ⁅a₁, b₁⁆ * a₂
      = (a₂⁻¹ * a₁) * b₁ * a₁⁻¹ * (b₁⁻¹ * a₂) := by simp [commutatorElement_def, mul_assoc]
    _ = a₁ * (a₂⁻¹ * b₁) * a₁⁻¹ * (a₄⁻¹ * b₄⁻¹) := by simp [hc₁, hinv, mul_assoc]
    _ = a₁ * b₄ * (a₄ * a₁⁻¹) * a₄⁻¹ * b₄⁻¹ := by simp [hswap, mul_assoc]
    _ = a₁ * b₄ * a₁⁻¹ * b₄⁻¹ := by simp [hc₂, mul_assoc]
    _ = ⁅a₁, b₄⁆ := (commutatorElement_def a₁ b₄).symm

/-- **Itô's second cross-commutator conjugation identity**: if `B ≤ G` is abelian and
`b₁, b₂, b₃ ∈ B` satisfy `b₂⁻¹ * a₁ = a₃ * b₃`, then `b₂⁻¹ * ⁅a₁, b₁⁆ * b₂ = ⁅a₃, b₁⁆`. -/
theorem conj_commutatorElement_of_inv_mul_eq_prod {B : Subgroup G} [IsMulCommutative B]
    {a₁ a₃ b₁ b₂ b₃ : G} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hb₃ : b₃ ∈ B)
    (hprod : b₂⁻¹ * a₁ = a₃ * b₃) :
    b₂⁻¹ * ⁅a₁, b₁⁆ * b₂ = ⁅a₃, b₁⁆ := by
  have hc₁ : b₁⁻¹ * b₂ = b₂ * b₁⁻¹ := setLike_mul_comm (B.inv_mem hb₁) hb₂
  have hc₂ : b₃ * b₁ = b₁ * b₃ := setLike_mul_comm hb₃ hb₁
  have hinv : a₁⁻¹ * b₂ = b₃⁻¹ * a₃⁻¹ := by
    simpa only [mul_inv_rev, inv_inv] using congrArg Inv.inv hprod
  calc b₂⁻¹ * ⁅a₁, b₁⁆ * b₂
      = (b₂⁻¹ * a₁) * b₁ * a₁⁻¹ * (b₁⁻¹ * b₂) := by simp [commutatorElement_def, mul_assoc]
    _ = (a₃ * b₃) * b₁ * (a₁⁻¹ * b₂) * b₁⁻¹ := by simp [hprod, hc₁, mul_assoc]
    _ = a₃ * (b₃ * b₁) * b₃⁻¹ * a₃⁻¹ * b₁⁻¹ := by simp [hinv, mul_assoc]
    _ = a₃ * b₁ * a₃⁻¹ * b₁⁻¹ := by simp [hc₂, mul_assoc]
    _ = ⁅a₃, b₁⁆ := (commutatorElement_def a₃ b₁).symm

end ConjugationIdentities

/-! ### 4. Itô's Theorem on Products of Two Abelian Subgroups -/

section ItoTheorem

variable {G : Type*} [Group G]

/-- **Itô's generator commutativity**: in any group `G = A B` factorized by two abelian subgroups
`A` and `B`, any two cross-commutators `⁅a₁, b₁⁆` and `⁅a₂, b₂⁆` (`a₁, a₂ ∈ A`, `b₁, b₂ ∈ B`)
commute. -/
theorem IsFactorization.commute_commutatorElement {A B : Subgroup G}
    (h : A.IsFactorization B) [IsMulCommutative A] [IsMulCommutative B]
    {a₁ b₁ a₂ b₂ : G} (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ B) (ha₂ : a₂ ∈ A) (hb₂ : b₂ ∈ B) :
    Commute ⁅a₁, b₁⁆ ⁅a₂, b₂⁆ := by
  obtain ⟨a₃, ha₃, b₃, hb₃, hprod⟩ := h.exists_mul_eq (b₂⁻¹ * a₁)
  obtain ⟨b₄, hb₄, a₄, ha₄, hswap⟩ := h.symm.exists_mul_eq (a₂⁻¹ * b₁)
  have h1 : a₂⁻¹ * ⁅a₁, b₁⁆ * a₂ = ⁅a₁, b₄⁆ :=
    conj_commutatorElement_of_inv_mul_eq_swap ha₁ ha₂ ha₄ hswap.symm
  have h2 : b₂⁻¹ * ⁅a₁, b₄⁆ * b₂ = ⁅a₃, b₄⁆ :=
    conj_commutatorElement_of_inv_mul_eq_prod hb₄ hb₂ hb₃ hprod.symm
  have h3 : b₂⁻¹ * ⁅a₁, b₁⁆ * b₂ = ⁅a₃, b₁⁆ :=
    conj_commutatorElement_of_inv_mul_eq_prod hb₁ hb₂ hb₃ hprod.symm
  have h4 : a₂⁻¹ * ⁅a₃, b₁⁆ * a₂ = ⁅a₃, b₄⁆ :=
    conj_commutatorElement_of_inv_mul_eq_swap ha₃ ha₂ ha₄ hswap.symm
  have heq : b₂⁻¹ * (a₂⁻¹ * ⁅a₁, b₁⁆ * a₂) * b₂ = a₂⁻¹ * (b₂⁻¹ * ⁅a₁, b₁⁆ * b₂) * a₂ := by
    rw [h1, h2, h3, h4]
  rw [commute_iff_eq]
  calc ⁅a₁, b₁⁆ * ⁅a₂, b₂⁆
      = a₂ * b₂ * (b₂⁻¹ * (a₂⁻¹ * ⁅a₁, b₁⁆ * a₂) * b₂) * (a₂⁻¹ * b₂⁻¹) := by
          simp [commutatorElement_def a₂ b₂, mul_assoc]
    _ = a₂ * b₂ * (a₂⁻¹ * (b₂⁻¹ * ⁅a₁, b₁⁆ * b₂) * a₂) * (a₂⁻¹ * b₂⁻¹) := by rw [heq]
    _ = ⁅a₂, b₂⁆ * ⁅a₁, b₁⁆ := by simp [commutatorElement_def a₂ b₂, mul_assoc]

/-- **Itô's theorem (mutual commutator form)**: if `G = A B` with `A` and `B` abelian, then the
mutual commutator subgroup `⁅A, B⁆` is abelian. -/
theorem IsFactorization.isMulCommutative_commutator_factors {A B : Subgroup G}
    (h : A.IsFactorization B) [IsMulCommutative A] [IsMulCommutative B] :
    IsMulCommutative (⁅A, B⁆ : Subgroup G) := by
  rw [Subgroup.commutator_def]
  refine isMulCommutative_closure fun x hx y hy _ ↦ ?_
  rcases hx with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
  rcases hy with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
  exact h.commute_commutatorElement ha₁ hb₁ ha₂ hb₂

/-- If `G = A B` with `A` and `B` abelian, then `⁅⁅A, B⁆, ⁅A, B⁆⁆ = ⊥`. -/
theorem IsFactorization.commutator_factors_commutator_eq_bot {A B : Subgroup G}
    (h : A.IsFactorization B) [IsMulCommutative A] [IsMulCommutative B] :
    ⁅⁅A, B⁆, ⁅A, B⁆⁆ = ⊥ :=
  commutator_self_eq_bot_iff.mpr h.isMulCommutative_commutator_factors

/-- **Itô's theorem (1955)**: if a group `G` is the product of two abelian subgroups (`G = A B`),
then its derived subgroup `_root_.commutator G` is abelian. -/
theorem IsFactorization.isMulCommutative_commutator {A B : Subgroup G}
    (h : A.IsFactorization B) [IsMulCommutative A] [IsMulCommutative B] :
    IsMulCommutative (_root_.commutator G) :=
  h.commutator_eq_commutator_factors ▸ h.isMulCommutative_commutator_factors

/-- **Itô's theorem (derived series form)**: if `G = A B` with `A` and `B` abelian, then the
second derived subgroup vanishes (`Subgroup.derivedSeries G 2 = ⊥`), so `G` is metabelian. -/
theorem IsFactorization.derivedSeries_two_eq_bot {A B : Subgroup G}
    (h : A.IsFactorization B) [IsMulCommutative A] [IsMulCommutative B] :
    Subgroup.derivedSeries G 2 = ⊥ := by
  rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_one,
    h.commutator_eq_commutator_factors]
  exact h.commutator_factors_commutator_eq_bot

/-- **Itô's theorem (solvability)**: every group `G = A B` factorized by two abelian subgroups is
solvable (`Group.IsSolvable G`). -/
theorem IsFactorization.isSolvable {A B : Subgroup G}
    (h : A.IsFactorization B) [IsMulCommutative A] [IsMulCommutative B] :
    Group.IsSolvable G :=
  (Group.isSolvable_def G).mpr ⟨2, h.derivedSeries_two_eq_bot⟩

/-- **Local Itô theorem (mutual commutator form)**: if abelian subgroups `A` and `B` locally
factor `H ≤ G`, then `⁅A, B⁆` is abelian. -/
theorem IsLocalFactorization.isMulCommutative_commutator_factors {A B H : Subgroup G}
    (h : A.IsLocalFactorization B H) [IsMulCommutative A] [IsMulCommutative B] :
    IsMulCommutative (⁅A, B⁆ : Subgroup G) := by
  have hA : IsMulCommutative (A.subgroupOf H) := isMulCommutative_subgroupOf A H
  have hB : IsMulCommutative (B.subgroupOf H) := isMulCommutative_subgroupOf B H
  have hbot : ⁅⁅A, B⁆, ⁅A, B⁆⁆ = ⊥ := by
    have hmap :=
      congrArg (map H.subtype) h.isFactorization_subgroupOf.commutator_factors_commutator_eq_bot
    simpa only [map_commutator, Subgroup.map_bot, map_subgroupOf_eq_of_le h.left_le,
      map_subgroupOf_eq_of_le h.right_le] using hmap
  exact commutator_self_eq_bot_iff.mp hbot

/-- If abelian subgroups `A` and `B` locally factor `H ≤ G`, then `⁅⁅A, B⁆, ⁅A, B⁆⁆ = ⊥`. -/
theorem IsLocalFactorization.commutator_factors_commutator_eq_bot {A B H : Subgroup G}
    (h : A.IsLocalFactorization B H) [IsMulCommutative A] [IsMulCommutative B] :
    ⁅⁅A, B⁆, ⁅A, B⁆⁆ = ⊥ :=
  commutator_self_eq_bot_iff.mpr h.isMulCommutative_commutator_factors

/-- If abelian subgroups `A` and `B` locally factor `H ≤ G`, then `⁅H, H⁆` is abelian. -/
theorem IsLocalFactorization.isMulCommutative_commutator_subgroup {A B H : Subgroup G}
    (h : A.IsLocalFactorization B H) [IsMulCommutative A] [IsMulCommutative B] :
    IsMulCommutative (⁅H, H⁆ : Subgroup G) :=
  h.commutator_subgroup_eq_commutator_factors ▸ h.isMulCommutative_commutator_factors

/-- **Local Itô theorem (commutator form)**: if abelian subgroups `A` and `B` locally factor
`H ≤ G`, then `_root_.commutator H` is abelian. -/
theorem IsLocalFactorization.isMulCommutative_commutator {A B H : Subgroup G}
    (h : A.IsLocalFactorization B H) [IsMulCommutative A] [IsMulCommutative B] :
    IsMulCommutative (_root_.commutator H) := by
  have hA : IsMulCommutative (A.subgroupOf H) := isMulCommutative_subgroupOf A H
  have hB : IsMulCommutative (B.subgroupOf H) := isMulCommutative_subgroupOf B H
  exact h.isFactorization_subgroupOf.isMulCommutative_commutator

/-- **Local Itô theorem (derived series form)**: if abelian subgroups `A` and `B` locally factor
`H ≤ G`, then `Subgroup.derivedSeries H 2 = ⊥`. -/
theorem IsLocalFactorization.derivedSeries_two_eq_bot {A B H : Subgroup G}
    (h : A.IsLocalFactorization B H) [IsMulCommutative A] [IsMulCommutative B] :
    Subgroup.derivedSeries H 2 = ⊥ := by
  have hA : IsMulCommutative (A.subgroupOf H) := isMulCommutative_subgroupOf A H
  have hB : IsMulCommutative (B.subgroupOf H) := isMulCommutative_subgroupOf B H
  exact h.isFactorization_subgroupOf.derivedSeries_two_eq_bot

/-- **Local Itô theorem (solvability)**: if abelian subgroups `A` and `B` locally factor `H ≤ G`,
then `Group.IsSolvable H` holds. -/
theorem IsLocalFactorization.isSolvable {A B H : Subgroup G}
    (h : A.IsLocalFactorization B H) [IsMulCommutative A] [IsMulCommutative B] :
    Group.IsSolvable H := by
  have hA : IsMulCommutative (A.subgroupOf H) := isMulCommutative_subgroupOf A H
  have hB : IsMulCommutative (B.subgroupOf H) := isMulCommutative_subgroupOf B H
  exact h.isFactorization_subgroupOf.isSolvable

end ItoTheorem

/-! ### 5. Examples and Sharpness -/

section Examples

/- `Equiv.Perm (Fin 3)` ($S_3$) factors as the product of the cyclic subgroups
`zpowers (finRotate 3)` and `zpowers (Equiv.swap 0 1)`, is non-abelian and centerless, and has
vanishing second derived subgroup by Itô's theorem. -/
example :
    (zpowers (finRotate 3)).IsFactorization (zpowers (Equiv.swap (0 : Fin 3) 1)) ∧
      ¬ IsMulCommutative (Equiv.Perm (Fin 3)) ∧
      Subgroup.derivedSeries (Equiv.Perm (Fin 3)) 2 = ⊥ ∧
      center (Equiv.Perm (Fin 3)) = ⊥ := by
  let A : Subgroup (Equiv.Perm (Fin 3)) := zpowers (finRotate 3)
  let B : Subgroup (Equiv.Perm (Fin 3)) := zpowers (Equiv.swap (0 : Fin 3) 1)
  have hrot : ∀ m : Fin 3, ((finRotate 3) ^ (m.val + 1)) 2 = m := by decide
  have hfix : ∀ τ : Equiv.Perm (Fin 3), τ 2 = 2 → τ = 1 ∨ τ = Equiv.swap 0 1 := by decide
  have hfact : A.IsFactorization B := by
    refine isFactorization_iff_exists_mul_eq.mpr fun σ ↦ ?_
    let a : Equiv.Perm (Fin 3) := (finRotate 3) ^ ((σ 2).val + 1)
    have ha : a ∈ A := npow_mem_zpowers (finRotate 3) ((σ 2).val + 1)
    have hb_fix : (a⁻¹ * σ) 2 = 2 := by
      have ha2 : a 2 = σ 2 := hrot (σ 2)
      calc (a⁻¹ * σ) 2 = a⁻¹ (a 2) := congrArg (⇑a⁻¹) ha2.symm
        _ = 2 := a.symm_apply_apply 2
    have hb : a⁻¹ * σ ∈ B := by
      rcases hfix (a⁻¹ * σ) hb_fix with h1 | hs
      · exact h1 ▸ B.one_mem
      · exact hs ▸ mem_zpowers (Equiv.swap (0 : Fin 3) 1)
    exact ⟨a, ha, a⁻¹ * σ, hb, mul_inv_cancel_left a σ⟩
  have hnotcomm : ¬ IsMulCommutative (Equiv.Perm (Fin 3)) := by
    intro hc
    have heq : finRotate 3 * Equiv.swap (0 : Fin 3) 1 =
        Equiv.swap (0 : Fin 3) 1 * finRotate 3 := mul_comm' _ _
    revert heq
    decide
  have hcenter : center (Equiv.Perm (Fin 3)) = ⊥ := by
    have htriv : ∀ σ : Equiv.Perm (Fin 3),
        Equiv.swap 0 1 * σ = σ * Equiv.swap 0 1 →
        Equiv.swap 1 2 * σ = σ * Equiv.swap 1 2 → σ = 1 := by decide
    refine le_bot_iff.mp fun σ hσ ↦ mem_bot.mpr ?_
    exact htriv σ (mem_center_iff.mp hσ (Equiv.swap 0 1))
      (mem_center_iff.mp hσ (Equiv.swap 1 2))
  exact ⟨hfact, hnotcomm, hfact.derivedSeries_two_eq_bot, hcenter⟩

/- Sharpness in `Equiv.Perm (Fin 4)` ($S_4$): the point stabilizer `Stab(3) ≅ S_3` is metabelian
and `zpowers (finRotate 4)` is cyclic with `Stab(3).IsFactorization (zpowers (finRotate 4))`, yet
`Subgroup.derivedSeries (Equiv.Perm (Fin 4)) 2 ≠ ⊥` and `_root_.commutator (Equiv.Perm (Fin 4))`
is non-abelian. Thus Itô's theorem fails if one abelian factor is relaxed to metabelian. -/
example :
    (MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4)).IsFactorization
        (zpowers (finRotate 4)) ∧
      Subgroup.derivedSeries (MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4)) 2 = ⊥ ∧
      Subgroup.derivedSeries (Equiv.Perm (Fin 4)) 2 ≠ ⊥ ∧
      ¬ IsMulCommutative (_root_.commutator (Equiv.Perm (Fin 4))) := by
  let A : Subgroup (Equiv.Perm (Fin 4)) := MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4)
  let B : Subgroup (Equiv.Perm (Fin 4)) := zpowers (finRotate 4)
  have hrot4 : ∀ m : Fin 4, ((finRotate 4) ^ (m.val + 1)) 3 = m := by decide
  have hfact : A.IsFactorization B := by
    refine (isFactorization_iff_exists_mul_eq.mpr fun σ ↦ ?_).symm
    let b : Equiv.Perm (Fin 4) := (finRotate 4) ^ ((σ 3).val + 1)
    have hb : b ∈ B := npow_mem_zpowers (finRotate 4) ((σ 3).val + 1)
    have ha : b⁻¹ * σ ∈ A := by
      rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]
      have hb3 : b 3 = σ 3 := hrot4 (σ 3)
      calc (b⁻¹ * σ) 3 = b⁻¹ (b 3) := congrArg (⇑b⁻¹) hb3.symm
        _ = 3 := b.symm_apply_apply 3
    exact ⟨b, hb, b⁻¹ * σ, ha, mul_inv_cancel_left b σ⟩
  let c₃ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
  let s₀₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let A₁ : Subgroup (Equiv.Perm (Fin 4)) := zpowers c₃
  let A₂ : Subgroup (Equiv.Perm (Fin 4)) := zpowers s₀₁
  have hc3_mem : A₁ ≤ A := zpowers_le.mpr (by
    rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]; decide)
  have hs01_mem : A₂ ≤ A := zpowers_le.mpr (by
    rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]; decide)
  have hc3_rot : ∀ m : Fin 4, m ≠ 3 → (c₃ ^ (m.val + 1)) 2 = m := by decide
  have hfix23 : ∀ τ : Equiv.Perm (Fin 4), τ 3 = 3 → τ 2 = 2 → τ = 1 ∨ τ = s₀₁ := by decide
  have hlocalA : A₁.IsLocalFactorization A₂ A := by
    refine isLocalFactorization_iff.mpr ⟨hc3_mem, hs01_mem,
      Set.Subset.antisymm (mul_subset hc3_mem hs01_mem) fun σ hσ ↦ ?_⟩
    have hσ3 : σ 3 = 3 := by
      rwa [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def] at hσ
    have hσ2_ne : σ 2 ≠ 3 := fun heq ↦ by
      have h23 : (2 : Fin 4) = 3 := σ.injective (heq.trans hσ3.symm)
      revert h23
      decide
    let u : Equiv.Perm (Fin 4) := c₃ ^ ((σ 2).val + 1)
    have hu : u ∈ A₁ := npow_mem_zpowers c₃ ((σ 2).val + 1)
    have hv3 : (u⁻¹ * σ) 3 = 3 := by
      have huA : u⁻¹ ∈ A := A.inv_mem (hc3_mem hu)
      have huA3 : u⁻¹ 3 = 3 := by rwa [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def] at huA
      calc (u⁻¹ * σ) 3 = u⁻¹ 3 := congrArg (⇑u⁻¹) hσ3
        _ = 3 := huA3
    have hv2 : (u⁻¹ * σ) 2 = 2 := by
      have hu2 : u 2 = σ 2 := hc3_rot (σ 2) hσ2_ne
      calc (u⁻¹ * σ) 2 = u⁻¹ (u 2) := congrArg (⇑u⁻¹) hu2.symm
        _ = 2 := u.symm_apply_apply 2
    have hv : u⁻¹ * σ ∈ A₂ := by
      rcases hfix23 (u⁻¹ * σ) hv3 hv2 with h1 | hs
      · exact h1 ▸ A₂.one_mem
      · exact hs ▸ mem_zpowers s₀₁
    exact ⟨u, hu, u⁻¹ * σ, hv, mul_inv_cancel_left u σ⟩
  have hderA : Subgroup.derivedSeries A 2 = ⊥ := hlocalA.derivedSeries_two_eq_bot
  let x : Equiv.Perm (Fin 4) := ⁅Equiv.swap (0 : Fin 4) 1, Equiv.swap (1 : Fin 4) 2⁆
  let y : Equiv.Perm (Fin 4) := ⁅Equiv.swap (0 : Fin 4) 1, Equiv.swap (1 : Fin 4) 3⁆
  have hx : x ∈ Subgroup.derivedSeries (Equiv.Perm (Fin 4)) 1 := by
    rw [Subgroup.derivedSeries_one, _root_.commutator_def]
    exact commutator_mem_commutator (mem_top _) (mem_top _)
  have hy : y ∈ Subgroup.derivedSeries (Equiv.Perm (Fin 4)) 1 := by
    rw [Subgroup.derivedSeries_one, _root_.commutator_def]
    exact commutator_mem_commutator (mem_top _) (mem_top _)
  have hxy_mem : ⁅x, y⁆ ∈ Subgroup.derivedSeries (Equiv.Perm (Fin 4)) 2 := by
    rw [Subgroup.derivedSeries_succ]
    exact commutator_mem_commutator hx hy
  have hxy_ne : ⁅x, y⁆ ≠ (1 : Equiv.Perm (Fin 4)) := by decide
  have hder4_ne : Subgroup.derivedSeries (Equiv.Perm (Fin 4)) 2 ≠ ⊥ := fun hbot ↦
    hxy_ne (mem_bot.mp (hbot ▸ hxy_mem))
  have hnotcomm4 : ¬ IsMulCommutative (_root_.commutator (Equiv.Perm (Fin 4))) := fun hc ↦ by
    apply hder4_ne
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_one]
    exact commutator_self_eq_bot_iff.mpr hc
  exact ⟨hfact, hderA, hder4_ne, hnotcomm4⟩

end Examples

end Subgroup
