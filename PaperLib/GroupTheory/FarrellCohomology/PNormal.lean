module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.Sylow

/-!
# Zassenhaus $p$-Normal Groups

This module formalizes Zassenhaus's notion of a $p$-normal group (`Group.IsPNormal`), together with
embedded Sylow center characterizations, normalizer-conjugacy criteria, Grün's fusion control for
Sylow centers, structural closure properties, and `[Nontrivial]` positive and negative witnesses.

A group $G$ is *$p$-normal* if whenever the center $Z(P)$ of a Sylow $p$-subgroup
$P \in \mathrm{Syl}_p(G)$ is contained in a Sylow $p$-subgroup $Q \in \mathrm{Syl}_p(G)$, we have
$Z(P) = Z(Q)$ as subgroups of $G$. When $p$ is prime and $\mathrm{Syl}_p(G)$ is finite, Sylow
conjugacy reduces this condition to any single Sylow $p$-subgroup $P$, and equivalently to the
normalizer condition $g Z(P) g^{-1} \le P \implies g \in N_G(Z(P))$ used in Grün's second theorem
and Swan's theorem on Farrell cohomology.

## Main declarations

- `Subgroup.map_subtype_center_eq_centralizer_inf`, `Subgroup.mem_map_subtype_center_iff`,
  `Subgroup.map_subtype_center_eq_self_iff`, `Subgroup.map_map_subtype_center_mulEquiv`,
  `Subgroup.conj_smul_map_subtype_center`, `Subgroup.normalizer_le_normalizer_map_subtype_center`:
  embedded center $Z(H) \le G$ and its conjugation/normalizer API.
- `Sylow.conj_smul_map_subtype_center`, `Sylow.le_normalizer_center`,
  `Sylow.normalizer_le_normalizer_center`, `Sylow.sylowNormalizerCenter`,
  `Sylow.center_le_of_le_normalizer_center`: Sylow $p$-subgroups inside $N_G(Z(P))$.
- `Group.IsPNormal`, `Group.isPNormal_def`, `Group.isPNormal_iff_forall_sylow`,
  `Group.isPNormal_iff_centralizer_inf`, `Group.isPNormal_iff_of_sylow`,
  `Group.isPNormal_iff_exists_sylow`, `Group.isPNormal_iff_forall_conj`,
  `Group.isPNormal_iff_normalizer_center_ge`: definition and equivalent characterizations of
  $p$-normal groups.
- `Group.IsPNormal.center_sylow_unique`, `Group.IsPNormal.sylow_le_normalizer_center`,
  `Group.IsPNormal.le_normalizer_center_iff`, `Group.IsPNormal.center_eq_of_le_normalizer_center`,
  `Group.IsPNormal.exists_mem_normalizer_center_smul_eq`,
  `Group.IsPNormal.exists_conj_eq_on_center`, `Group.IsPNormal.exists_conj_eq_of_mem_center`,
  `Group.IsPNormal.of_overgroup_sylow`: normalizer conjugacy and fusion control in $Z(P)$.
- `Group.IsPNormal.of_mulEquiv`, `Group.isPNormal_congr`, `Group.IsPNormal.of_subsingleton_sylow`,
  `Group.IsPNormal.of_sylow_normal`, `Group.IsPNormal.of_isPGroup`,
  `Group.IsPNormal.of_forall_isMulCommutative_sylow`, `Group.IsPNormal.of_isMulCommutative`,
  `Group.IsPNormal.of_commGroup`, `Group.IsPNormal.of_isMulCommutative_sylow`,
  `Group.IsPNormal.of_card_sylow_le_prime_sq`, `Group.IsPNormal.of_card_sylow_dvd_prime_sq`,
  `Group.IsPNormal.of_not_prime_cube_dvd_card`, `Group.IsPNormal.of_not_dvd_card`:
  invariance and sufficient criteria for $p$-normality.
- `Group.isPNormal_two_perm_fin_three`, `Group.isPNormal_three_perm_fin_three`,
  `Group.isPNormal_two_alternatingGroup_fin_four`,
  `Group.isPNormal_three_alternatingGroup_fin_four`,
  `Group.isPNormal_dihedralGroup`, `Group.not_isPNormal_two_perm_fin_four`:
  `[Nontrivial]` positive and negative witnesses.
-/

public section

open scoped Pointwise

private lemma conj_smul_eq_self_iff_mem_normalizer {G : Type*} [Group G] {K : Subgroup G} {g : G} :
    MulAut.conj g • K = K ↔ g ∈ Subgroup.normalizer (K : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.pointwise_smul_def]
  rfl

/-! ### 1. Embedded centers of subgroups -/

namespace Subgroup

section SubgroupCenter

variable {G H : Type*} [Group G] [Group H]

/-- The image of the center of a subgroup `K ≤ G` under `K.subtype` equals
`Subgroup.centralizer (K : Set G) ⊓ K`. -/
theorem map_subtype_center_eq_centralizer_inf (K : Subgroup G) :
    (Subgroup.center K).map K.subtype = Subgroup.centralizer (K : Set G) ⊓ K := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_center_iff, Subgroup.coe_subtype, Subgroup.mem_inf,
    Subgroup.mem_centralizer_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨⟨y, hy⟩, hcomm, rfl⟩
    exact ⟨fun z hz ↦ congrArg Subtype.val (hcomm ⟨z, hz⟩), hy⟩
  · rintro ⟨hcomm, hx⟩
    exact ⟨⟨x, hx⟩, fun ⟨z, hz⟩ ↦ Subtype.ext (hcomm z hz), rfl⟩

/-- Membership characterization for the embedded center of a subgroup `K ≤ G`. -/
@[grind =]
theorem mem_map_subtype_center_iff {K : Subgroup G} {x : G} :
    x ∈ (Subgroup.center K).map K.subtype ↔ x ∈ K ∧ ∀ y ∈ K, y * x = x * y := by
  rw [map_subtype_center_eq_centralizer_inf, Subgroup.mem_inf, Subgroup.mem_centralizer_iff,
    and_comm]
  rfl

/-- The embedded center of a subgroup `K ≤ G` equals `K` if and only if `K` is commutative. -/
theorem map_subtype_center_eq_self_iff (K : Subgroup G) :
    (Subgroup.center K).map K.subtype = K ↔ IsMulCommutative K := by
  rw [map_subtype_center_eq_centralizer_inf, inf_eq_right,
    Subgroup.le_centralizer_iff_isMulCommutative]

/-- A group isomorphism carries the embedded center of `K ≤ G` to the embedded center of
`K.map e.toMonoidHom`. -/
theorem map_map_subtype_center_mulEquiv (e : G ≃* H) (K : Subgroup G) :
    ((Subgroup.center K).map K.subtype).map e.toMonoidHom =
      (Subgroup.center (K.map e.toMonoidHom)).map (K.map e.toMonoidHom).subtype := by
  ext x
  rw [Subgroup.mem_map, mem_map_subtype_center_iff]
  simp_rw [mem_map_subtype_center_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨a, ⟨haK, hacomm⟩, rfl⟩
    refine ⟨⟨a, haK, rfl⟩, ?_⟩
    rintro _ ⟨b, hbK, rfl⟩
    rw [← map_mul, ← map_mul, hacomm b hbK]
  · rintro ⟨⟨a, haK, rfl⟩, hcomm⟩
    refine ⟨a, ⟨haK, fun b hbK ↦ e.injective ?_⟩, rfl⟩
    rw [map_mul, map_mul]
    exact hcomm (e b) ⟨b, hbK, rfl⟩

/-- Conjugation by `g : G` carries the embedded center of `K ≤ G` to the embedded center of
`MulAut.conj g • K`. -/
theorem conj_smul_map_subtype_center (g : G) (K : Subgroup G) :
    MulAut.conj g • ((Subgroup.center K).map K.subtype) =
      (Subgroup.center (MulAut.conj g • K : Subgroup G)).map
        (MulAut.conj g • K : Subgroup G).subtype := by
  change ((Subgroup.center K).map K.subtype).map (MulAut.conj g).toMonoidHom =
    (Subgroup.center (K.map (MulAut.conj g).toMonoidHom)).map
      (K.map (MulAut.conj g).toMonoidHom).subtype
  exact map_map_subtype_center_mulEquiv (MulAut.conj g) K

/-- Every element normalizing `K ≤ G` also normalizes its embedded center. -/
theorem normalizer_le_normalizer_map_subtype_center (K : Subgroup G) :
    Subgroup.normalizer (K : Set G) ≤
      Subgroup.normalizer (((Subgroup.center K).map K.subtype : Subgroup G) : Set G) := by
  intro g hg
  rw [← conj_smul_eq_self_iff_mem_normalizer] at hg ⊢
  rw [conj_smul_map_subtype_center, hg]

end SubgroupCenter

end Subgroup

/-! ### 2. Embedded centers of Sylow $p$-subgroups and their normalizers -/

namespace Sylow

section SylowCenter

variable {p : ℕ} {G : Type*} [Group G]

/-- Conjugation by `g : G` carries the embedded center of `P : Sylow p G` to the embedded center of
`g • P`. -/
theorem conj_smul_map_subtype_center (g : G) (P : Sylow p G) :
    MulAut.conj g • ((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype) =
      (Subgroup.center ((g • P : Sylow p G) : Subgroup G)).map
        ((g • P : Sylow p G) : Subgroup G).subtype := by
  rw [Sylow.coe_subgroup_smul]
  exact Subgroup.conj_smul_map_subtype_center g (P : Subgroup G)

/-- A Sylow `p`-subgroup `P` is contained in the normalizer of its embedded center. -/
theorem le_normalizer_center (P : Sylow p G) :
    (P : Subgroup G) ≤
      Subgroup.normalizer
        (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G) : Set G) :=
  Subgroup.le_normalizer.trans (Subgroup.normalizer_le_normalizer_map_subtype_center _)

/-- The normalizer of a Sylow `p`-subgroup `P` is contained in the normalizer of its embedded
center. -/
theorem normalizer_le_normalizer_center (P : Sylow p G) :
    Subgroup.normalizer (P : Set G) ≤
      Subgroup.normalizer
        (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G) : Set G) :=
  Subgroup.normalizer_le_normalizer_map_subtype_center (P : Subgroup G)

/-- A Sylow `p`-subgroup `P` of `G` viewed as a Sylow `p`-subgroup of `N_G(Z(P))`. -/
def sylowNormalizerCenter (P : Sylow p G) :
    Sylow p
      (Subgroup.normalizer
        (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G) : Set G)) :=
  P.subtype P.le_normalizer_center

@[simp]
theorem coe_sylowNormalizerCenter (P : Sylow p G) :
    (P.sylowNormalizerCenter :
      Subgroup
        (Subgroup.normalizer
          (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G) :
            Set G))) =
      (P : Subgroup G).subgroupOf
        (Subgroup.normalizer
          (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G) :
            Set G)) := by
  rfl

/-- Mapping `P.sylowNormalizerCenter` back into `G` recovers `P`. -/
theorem map_subtype_sylowNormalizerCenter (P : Sylow p G) :
    let N := Subgroup.normalizer
      (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G) : Set G)
    (P.sylowNormalizerCenter : Subgroup N).map N.subtype = (P : Subgroup G) := by
  intro N
  rw [coe_sylowNormalizerCenter, Subgroup.map_subgroupOf_eq_of_le P.le_normalizer_center]

/-- Any Sylow `p`-subgroup `Q` of `G` contained in `N_G(Z(P))` contains `Z(P)`. -/
theorem center_le_of_le_normalizer_center (P Q : Sylow p G)
    (hQ : (Q : Subgroup G) ≤
      Subgroup.normalizer
        (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G) : Set G)) :
    (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype ≤ (Q : Subgroup G) := by
  let Z : Subgroup G := (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype
  let N : Subgroup G := Subgroup.normalizer (Z : Set G)
  have hZP : IsPGroup p Z := P.isPGroup.to_le (Subgroup.map_subtype_le _)
  have hZN : IsPGroup p (Z.subgroupOf N) :=
    hZP.of_equiv (Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer).symm
  have hle : Z.subgroupOf N ≤ (Q.subtype hQ : Subgroup N) :=
    hZN.le_sylow_of_normal (Q.subtype hQ)
  intro z hz
  exact hle (show (⟨z, Subgroup.le_normalizer hz⟩ : N) ∈ Z.subgroupOf N from hz)

end SylowCenter

end Sylow

/-! ### 3. Zassenhaus $p$-normal groups -/

namespace Group

/-- A group `G` is *$p$-normal* (in the sense of Zassenhaus) if whenever the embedded center of a
Sylow `p`-subgroup `P` of `G` is contained in a Sylow `p`-subgroup `Q` of `G`, the embedded centers
of `P` and `Q` coincide. -/
def IsPNormal (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ P Q : Sylow p G,
    (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype ≤ (Q : Subgroup G) →
    (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype =
      (Subgroup.center (Q : Subgroup G)).map (Q : Subgroup G).subtype

/-- Definitional expansion of `Group.IsPNormal`. -/
theorem isPNormal_def (p : ℕ) (G : Type*) [Group G] :
    IsPNormal p G =
      ∀ P Q : Sylow p G,
        (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype ≤ (Q : Subgroup G) →
        (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype =
          (Subgroup.center (Q : Subgroup G)).map (Q : Subgroup G).subtype := by
  rfl

section Basic

variable {p : ℕ} {G H : Type*} [Group G] [Group H]

/-- Characterization of `Group.IsPNormal` via all pairs of Sylow `p`-subgroups. -/
theorem isPNormal_iff_forall_sylow :
    IsPNormal p G ↔
      ∀ P Q : Sylow p G,
        (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype ≤ (Q : Subgroup G) →
        (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype =
          (Subgroup.center (Q : Subgroup G)).map (Q : Subgroup G).subtype := by
  rfl

/-- Characterization of `Group.IsPNormal` via centralizer intersections
`Subgroup.centralizer (P : Set G) ⊓ P`. -/
theorem isPNormal_iff_centralizer_inf :
    IsPNormal p G ↔
      ∀ P Q : Sylow p G,
        Subgroup.centralizer (P : Set G) ⊓ (P : Subgroup G) ≤ (Q : Subgroup G) →
        Subgroup.centralizer (P : Set G) ⊓ (P : Subgroup G) =
          Subgroup.centralizer (Q : Set G) ⊓ (Q : Subgroup G) := by
  simp only [isPNormal_iff_forall_sylow, Subgroup.map_subtype_center_eq_centralizer_inf,
    Sylow.coe_coe]

/-- In a `p`-normal group, if `Z(P) ≤ Q` for Sylow `p`-subgroups `P` and `Q`, then `Z(P) = Z(Q)`. -/
theorem IsPNormal.center_eq_of_le (hG : IsPNormal p G) {P Q : Sylow p G}
    (h : (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype ≤ (Q : Subgroup G)) :
    (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype =
      (Subgroup.center (Q : Subgroup G)).map (Q : Subgroup G).subtype :=
  hG P Q h

/-- In a `p`-normal group, any two Sylow `p`-subgroups whose centers lie in a common Sylow
`p`-subgroup `Q` have the same embedded center. -/
theorem IsPNormal.center_sylow_unique (hG : IsPNormal p G) {P₁ P₂ Q : Sylow p G}
    (h₁ : (Subgroup.center (P₁ : Subgroup G)).map (P₁ : Subgroup G).subtype ≤ (Q : Subgroup G))
    (h₂ : (Subgroup.center (P₂ : Subgroup G)).map (P₂ : Subgroup G).subtype ≤ (Q : Subgroup G)) :
    (Subgroup.center (P₁ : Subgroup G)).map (P₁ : Subgroup G).subtype =
      (Subgroup.center (P₂ : Subgroup G)).map (P₂ : Subgroup G).subtype :=
  (hG P₁ Q h₁).trans (hG P₂ Q h₂).symm

/-- In a `p`-normal group, if a conjugate `MulAut.conj g • Z(P)` lies inside `P`, then `g`
normalizes `Z(P)`. -/
theorem IsPNormal.mem_normalizer_center_of_conj_smul_le (hG : IsPNormal p G) (P : Sylow p G)
    {g : G}
    (hg : MulAut.conj g • ((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype) ≤
      (P : Subgroup G)) :
    g ∈ Subgroup.normalizer
      (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G) :
        Set G) := by
  rw [← conj_smul_eq_self_iff_mem_normalizer, Sylow.conj_smul_map_subtype_center]
  exact hG (g • P) P (by rwa [← Sylow.conj_smul_map_subtype_center])

/-- In a `p`-normal group, every Sylow `p`-subgroup `Q` containing `Z(P)` lies in `N_G(Z(P))`. -/
theorem IsPNormal.sylow_le_normalizer_center (hG : IsPNormal p G) {P Q : Sylow p G}
    (h : (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype ≤ (Q : Subgroup G)) :
    (Q : Subgroup G) ≤
      Subgroup.normalizer
        (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G) :
          Set G) := by
  rw [hG P Q h]
  exact Q.le_normalizer_center

/-- In a `p`-normal group, a Sylow `p`-subgroup `Q` lies in `N_G(Z(P))` if and only if
`Z(P) ≤ Q`. -/
theorem IsPNormal.le_normalizer_center_iff (hG : IsPNormal p G) (P Q : Sylow p G) :
    (Q : Subgroup G) ≤
      Subgroup.normalizer
        (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G) : Set G) ↔
      (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype ≤ (Q : Subgroup G) :=
  ⟨Sylow.center_le_of_le_normalizer_center P Q, hG.sylow_le_normalizer_center⟩

/-- In a `p`-normal group, every Sylow `p`-subgroup `Q` contained in `N_G(Z(P))` has the same
embedded center as `P`. -/
theorem IsPNormal.center_eq_of_le_normalizer_center (hG : IsPNormal p G) {P Q : Sylow p G}
    (hQ : (Q : Subgroup G) ≤
      Subgroup.normalizer
        (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G) : Set G)) :
    (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype =
      (Subgroup.center (Q : Subgroup G)).map (Q : Subgroup G).subtype :=
  hG P Q (Sylow.center_le_of_le_normalizer_center P Q hQ)

end Basic

section Conjugacy

variable {p : ℕ} {G : Type*} [Group G] [Fact p.Prime] [Finite (Sylow p G)]

/-- When `p` is prime and `Sylow p G` is finite, `G` is `p`-normal if and only if for a fixed Sylow
`p`-subgroup `P`, every Sylow `p`-subgroup `Q` containing `Z(P)` has `Z(P) = Z(Q)`. -/
theorem isPNormal_iff_of_sylow (P : Sylow p G) :
    IsPNormal p G ↔
      ∀ Q : Sylow p G,
        (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype ≤ (Q : Subgroup G) →
        (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype =
          (Subgroup.center (Q : Subgroup G)).map (Q : Subgroup G).subtype := by
  refine ⟨fun hG Q hQ ↦ hG P Q hQ, fun hP P' Q' hle ↦ ?_⟩
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P' P
  have hle' :
      (Subgroup.center ((g • P' : Sylow p G) : Subgroup G)).map
          ((g • P' : Sylow p G) : Subgroup G).subtype ≤ ((g • Q' : Sylow p G) : Subgroup G) := by
    rw [← Sylow.conj_smul_map_subtype_center, Sylow.coe_subgroup_smul]
    exact Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hle
  have heq := hP (g • Q') hle'
  rw [← Sylow.conj_smul_map_subtype_center, ← Sylow.conj_smul_map_subtype_center] at heq
  exact MulAction.injective (MulAut.conj g) heq

/-- Zassenhaus's single-Sylow characterization: when `p` is prime and `Sylow p G` is finite, `G` is
`p`-normal if and only if there exists a Sylow `p`-subgroup `P` whose center is the center of every
Sylow `p`-subgroup containing it. -/
theorem isPNormal_iff_exists_sylow :
    IsPNormal p G ↔
      ∃ P : Sylow p G, ∀ Q : Sylow p G,
        (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype ≤ (Q : Subgroup G) →
        (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype =
          (Subgroup.center (Q : Subgroup G)).map (Q : Subgroup G).subtype := by
  refine ⟨fun hG ↦ ?_, fun ⟨P, hP⟩ ↦ (isPNormal_iff_of_sylow P).mpr hP⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  exact ⟨P, fun Q hQ ↦ hG P Q hQ⟩

/-- Conjugate-Sylow characterization of `Group.IsPNormal` for a fixed Sylow `p`-subgroup `P`. -/
theorem isPNormal_iff_forall_conj (P : Sylow p G) :
    IsPNormal p G ↔
      ∀ g : G,
        (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype ≤
          ((g • P : Sylow p G) : Subgroup G) →
        (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype =
          (Subgroup.center ((g • P : Sylow p G) : Subgroup G)).map
            ((g • P : Sylow p G) : Subgroup G).subtype := by
  rw [isPNormal_iff_of_sylow P]
  refine ⟨fun h g hg ↦ h (g • P) hg, fun h Q hQ ↦ ?_⟩
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P Q
  exact h g hQ

/-- Normalizer characterization of `Group.IsPNormal` (key step for Grün–Swan transfer): when `p` is
prime and `Sylow p G` is finite, `G` is `p`-normal if and only if for a Sylow `p`-subgroup `P`,
every `g : G` conjugating `Z(P)` into `P` already belongs to `N_G(Z(P))`. -/
theorem isPNormal_iff_normalizer_center_ge (P : Sylow p G) :
    IsPNormal p G ↔
      ∀ g : G,
        MulAut.conj g • ((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype) ≤
          (P : Subgroup G) →
        g ∈ Subgroup.normalizer
          (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G) :
            Set G) := by
  refine ⟨fun hG g hg ↦ hG.mem_normalizer_center_of_conj_smul_le P hg, fun h ↦ ?_⟩
  rw [isPNormal_iff_of_sylow P]
  intro Q hZQ
  obtain ⟨g, hgQ⟩ := MulAction.exists_smul_eq G Q P
  have hle :
      MulAut.conj g • ((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype) ≤
        (P : Subgroup G) := by
    calc
      MulAut.conj g • ((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype) ≤
          MulAut.conj g • (Q : Subgroup G) :=
        Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hZQ
      _ = (P : Subgroup G) := by rw [← Sylow.coe_subgroup_smul, hgQ]
  have hgn : MulAut.conj g • ((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype) =
      (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype :=
    conj_smul_eq_self_iff_mem_normalizer.mpr (h g hle)
  have hQeq :
      MulAut.conj g • ((Subgroup.center (Q : Subgroup G)).map (Q : Subgroup G).subtype) =
        (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype := by
    rw [Sylow.conj_smul_map_subtype_center, hgQ]
  exact MulAction.injective (MulAut.conj g) (hgn.trans hQeq.symm)

/-- In a `p`-normal group, any Sylow `p`-subgroup `Q` containing `Z(P)` is conjugate to `P` by an
element of `N_G(Z(P))`. -/
theorem IsPNormal.exists_mem_normalizer_center_smul_eq (hG : IsPNormal p G) {P Q : Sylow p G}
    (h : (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype ≤ (Q : Subgroup G)) :
    ∃ n ∈ Subgroup.normalizer
        (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G) : Set G),
      n • P = Q := by
  let N := Subgroup.normalizer
    (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G) : Set G)
  have hQN : (Q : Subgroup G) ≤ N := hG.sylow_le_normalizer_center h
  obtain ⟨n, hn⟩ := MulAction.exists_smul_eq N (P.subtype P.le_normalizer_center) (Q.subtype hQN)
  rw [Sylow.smul_subtype] at hn
  exact ⟨n.1, n.2, Sylow.subtype_injective hn⟩

/-- **Grün's fusion control for `Z(P)`**: in a `p`-normal group, if conjugation by `g⁻¹` maps a
subset `S ⊆ Z(P)` into `P`, then it agrees on `S` with conjugation by some `n⁻¹` with
`n ∈ N_G(Z(P))`. -/
theorem IsPNormal.exists_conj_eq_on_center (hG : IsPNormal p G) (P : Sylow p G) {S : Set G}
    (hS : S ⊆ ((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G))
    (g : G) (hSg : ∀ x ∈ S, g⁻¹ * x * g ∈ P) :
    ∃ n ∈ Subgroup.normalizer
        (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G) : Set G),
      ∀ x ∈ S, g⁻¹ * x * g = n⁻¹ * x * n := by
  let T : Set G := (fun x ↦ g⁻¹ * x * g) '' S
  let C : Subgroup G := Subgroup.centralizer T
  have hP_le : ((g⁻¹ • P : Sylow p G) : Subgroup G) ≤ C := by
    intro y hy
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨x, hxS, rfl⟩
    rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hy
    have haP : g * y * g⁻¹ ∈ (P : Subgroup G) := by
      simpa only [← map_inv, inv_inv, MulAut.smul_def, MulAut.conj_apply] using hy
    have hcomm : x * (g * y * g⁻¹) = (g * y * g⁻¹) * x :=
      ((Subgroup.mem_map_subtype_center_iff.mp (hS hxS)).2 (g * y * g⁻¹) haP).symm
    calc
      g⁻¹ * x * g * y = g⁻¹ * (x * (g * y * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * y * g⁻¹) * x) * g := by rw [hcomm]
      _ = y * (g⁻¹ * x * g) := by group
  have hZ_le : (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype ≤ C := by
    intro z hz
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨x, hxS, rfl⟩
    exact (Subgroup.mem_map_subtype_center_iff.mp hz).2 (g⁻¹ * x * g) (hSg x hxS)
  have hZP :
      IsPGroup p (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype).subgroupOf C) :=
    (P.isPGroup.to_le (Subgroup.map_subtype_le _)).of_equiv
      (Subgroup.subgroupOfEquivOfLe hZ_le).symm
  obtain ⟨Q, hZQ⟩ := hZP.exists_le_sylow
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq C ((g⁻¹ • P).subtype hP_le) Q
  rw [Sylow.smul_subtype] at hc
  have hZ_le_conj :
      (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype ≤
        (((c : G) * g⁻¹) • P : Sylow p G).toSubgroup := by
    intro z hz
    have hmem : (⟨z, hZ_le hz⟩ : C) ∈ Q := hZQ hz
    rw [← hc] at hmem
    have hmem' : z ∈ (((c : G) • (g⁻¹ • P) : Sylow p G) : Subgroup G) := hmem
    rwa [← mul_smul] at hmem'
  have hcg_norm :
      (c : G) * g⁻¹ ∈ Subgroup.normalizer
        (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G) :
          Set G) := by
    rw [← conj_smul_eq_self_iff_mem_normalizer, Sylow.conj_smul_map_subtype_center]
    exact (hG P (((c : G) * g⁻¹) • P) hZ_le_conj).symm
  refine ⟨g * (c : G)⁻¹, ?_, fun x hxS ↦ ?_⟩
  · have hinv : ((c : G) * g⁻¹)⁻¹ ∈ Subgroup.normalizer
        (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G) : Set G) :=
      Subgroup.inv_mem _ hcg_norm
    simpa only [mul_inv_rev, inv_inv] using hinv
  · have hc_comm : g⁻¹ * x * g * (c : G) = (c : G) * (g⁻¹ * x * g) :=
      Subgroup.mem_centralizer_iff.mp c.2 (g⁻¹ * x * g) ⟨x, hxS, rfl⟩
    calc
      g⁻¹ * x * g = (c : G) * (g⁻¹ * x * g) * (c : G)⁻¹ := by
        rw [← hc_comm, mul_inv_cancel_right]
      _ = (g * (c : G)⁻¹)⁻¹ * x * (g * (c : G)⁻¹) := by group

/-- Single-element specialization of `Group.IsPNormal.exists_conj_eq_on_center`: if `x ∈ Z(P)` and
`g⁻¹ * x * g ∈ P`, then `g⁻¹ * x * g = n⁻¹ * x * n` for some `n ∈ N_G(Z(P))`. -/
theorem IsPNormal.exists_conj_eq_of_mem_center (hG : IsPNormal p G) (P : Sylow p G) {x g : G}
    (hx : x ∈ (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype)
    (hgx : g⁻¹ * x * g ∈ P) :
    ∃ n ∈ Subgroup.normalizer
        (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G) : Set G),
      g⁻¹ * x * g = n⁻¹ * x * n := by
  obtain ⟨n, hn, hEq⟩ := hG.exists_conj_eq_on_center P (Set.singleton_subset_iff.mpr hx) g
    (fun y hy ↦ by rwa [Set.mem_singleton_iff.mp hy])
  exact ⟨n, hn, hEq x (Set.mem_singleton x)⟩

end Conjugacy

/-- An overgroup `H ≤ G` of a Sylow `p`-subgroup `P` of a `p`-normal group `G` is `p`-normal. -/
theorem IsPNormal.of_overgroup_sylow {p : ℕ} {G : Type*} [Group G] [Fact p.Prime]
    {H : Subgroup G} [Finite (Sylow p H)] (hG : IsPNormal p G) (P : Sylow p G)
    (hPH : (P : Subgroup G) ≤ H) : IsPNormal p H := by
  rw [isPNormal_iff_of_sylow (P.subtype hPH)]
  intro Q hle
  obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq H (P.subtype hPH) Q
  rw [Sylow.smul_subtype] at hle ⊢
  have hleG :
      (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype ≤
        (((h : G) • P : Sylow p G) : Subgroup G) := by
    intro x hx
    have hxH : x ∈ H := hPH (Subgroup.map_subtype_le _ hx)
    have hmem : (⟨x, hxH⟩ : H) ∈
        (Subgroup.center (P.subtype hPH : Subgroup H)).map
          (P.subtype hPH : Subgroup H).subtype := by
      rw [Subgroup.mem_map_subtype_center_iff] at hx ⊢
      exact ⟨hx.1, fun ⟨y, _⟩ hyP ↦ Subtype.ext (hx.2 y hyP)⟩
    exact hle hmem
  have heqG := hG P ((h : G) • P) hleG
  ext ⟨x, hxH⟩
  rw [Subgroup.mem_map_subtype_center_iff, Subgroup.mem_map_subtype_center_iff]
  have hxEq := SetLike.ext_iff.mp heqG x
  simp only [Subgroup.mem_map_subtype_center_iff] at hxEq
  constructor
  · rintro ⟨hxP, hxcomm⟩
    have hx' : x ∈ (((h : G) • P : Sylow p G) : Subgroup G) ∧
        ∀ y ∈ (((h : G) • P : Sylow p G) : Subgroup G), y * x = x * y :=
      hxEq.mp ⟨hxP, fun y hyP ↦ congrArg Subtype.val (hxcomm ⟨y, hPH hyP⟩ hyP)⟩
    exact ⟨hx'.1, fun ⟨y, _⟩ hy ↦ Subtype.ext (hx'.2 y hy)⟩
  · rintro ⟨hxQ, hxcomm⟩
    have hx' : x ∈ (P : Subgroup G) ∧ ∀ y ∈ (P : Subgroup G), y * x = x * y :=
      hxEq.mpr ⟨hxQ, fun y hyQ ↦
        congrArg Subtype.val (hxcomm ⟨y, Sylow.smul_le hPH h hyQ⟩ hyQ)⟩
    exact ⟨hx'.1, fun ⟨y, _⟩ hy ↦ Subtype.ext (hx'.2 y hy)⟩

/-! ### 4. Invariance and sufficient criteria for $p$-normality -/

section Criteria

variable {p : ℕ} {G H : Type*} [Group G] [Group H]

private def mapSylowOfMulEquiv (e : G ≃* H) (P : Sylow p G) : Sylow p H :=
  P.comapOfInjective e.symm.toMonoidHom e.symm.injective (by
    rw [MonoidHom.range_eq_top.mpr e.symm.surjective]
    exact le_top)

private lemma coe_mapSylowOfMulEquiv (e : G ≃* H) (P : Sylow p G) :
    (mapSylowOfMulEquiv e P : Subgroup H) = (P : Subgroup G).map e.toMonoidHom := by
  ext y
  change e.symm y ∈ P ↔ ∃ x ∈ P, e x = y
  exact ⟨fun h ↦ ⟨e.symm y, h, e.apply_symm_apply y⟩,
    fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx⟩

/-- `Group.IsPNormal` is preserved by group isomorphisms. -/
theorem IsPNormal.of_mulEquiv (hG : IsPNormal p G) (e : G ≃* H) : IsPNormal p H := by
  intro P Q hle
  let P' : Sylow p G := mapSylowOfMulEquiv e.symm P
  let Q' : Sylow p G := mapSylowOfMulEquiv e.symm Q
  have hP' : (P' : Subgroup G).map e.toMonoidHom = (P : Subgroup H) := by
    rw [coe_mapSylowOfMulEquiv, Subgroup.map_map]
    ext y
    simp
  have hQ' : (Q' : Subgroup G).map e.toMonoidHom = (Q : Subgroup H) := by
    rw [coe_mapSylowOfMulEquiv, Subgroup.map_map]
    ext y
    simp
  have hZP :
      ((Subgroup.center (P' : Subgroup G)).map (P' : Subgroup G).subtype).map e.toMonoidHom =
        (Subgroup.center (P : Subgroup H)).map (P : Subgroup H).subtype := by
    rw [Subgroup.map_map_subtype_center_mulEquiv, hP']
  have hZQ :
      ((Subgroup.center (Q' : Subgroup G)).map (Q' : Subgroup G).subtype).map e.toMonoidHom =
        (Subgroup.center (Q : Subgroup H)).map (Q : Subgroup H).subtype := by
    rw [Subgroup.map_map_subtype_center_mulEquiv, hQ']
  have hle' :
      (Subgroup.center (P' : Subgroup G)).map (P' : Subgroup G).subtype ≤ (Q' : Subgroup G) := by
    intro x hx
    have hmem : e x ∈ (Q : Subgroup H) := hle (hZP ▸ Subgroup.mem_map_of_mem e.toMonoidHom hx)
    rw [← hQ'] at hmem
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hmem
    exact e.injective hyx ▸ hy
  rw [← hZP, ← hZQ, hG P' Q' hle']

/-- Isomorphic groups are simultaneously `p`-normal. -/
theorem isPNormal_congr (e : G ≃* H) : IsPNormal p G ↔ IsPNormal p H :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- Any group with at most one Sylow `p`-subgroup is `p`-normal. -/
theorem IsPNormal.of_subsingleton_sylow [Subsingleton (Sylow p G)] : IsPNormal p G := by
  intro P Q _
  rw [Subsingleton.elim P Q]

/-- Any group admitting a normal Sylow `p`-subgroup is `p`-normal. -/
theorem IsPNormal.of_sylow_normal [Fact p.Prime] [Finite (Sylow p G)] (P : Sylow p G)
    [hP : P.Normal] : IsPNormal p G := by
  have : Unique (Sylow p G) := Sylow.unique_of_normal P hP
  exact IsPNormal.of_subsingleton_sylow

/-- Every `p`-group is `p`-normal. -/
theorem IsPNormal.of_isPGroup (hG : IsPGroup p G) : IsPNormal p G := by
  have : Subsingleton (Sylow p G) :=
    ⟨fun P Q ↦ Sylow.ext ((P.maximal_isPGroup.eq_of_le (hG.to_subgroup ⊤) le_top).trans
      (Q.maximal_isPGroup.eq_of_le (hG.to_subgroup ⊤) le_top).symm)⟩
  exact IsPNormal.of_subsingleton_sylow

/-- If every Sylow `p`-subgroup of `G` is commutative, then `G` is `p`-normal. -/
theorem IsPNormal.of_forall_isMulCommutative_sylow
    (h : ∀ P : Sylow p G, IsMulCommutative (P : Subgroup G)) : IsPNormal p G := by
  intro P Q hle
  have hP := h P
  rw [(Subgroup.map_subtype_center_eq_self_iff (P : Subgroup G)).mpr hP] at hle
  have hPQ : (P : Subgroup G) = (Q : Subgroup G) :=
    (P.maximal_isPGroup.eq_of_ge Q.isPGroup hle).symm
  rw [Sylow.ext hPQ]

/-- Every commutative group (`IsMulCommutative G`) is `p`-normal. -/
theorem IsPNormal.of_isMulCommutative [IsMulCommutative G] : IsPNormal p G :=
  IsPNormal.of_forall_isMulCommutative_sylow fun _ ↦ inferInstance

/-- If a group has a commutative Sylow `p`-subgroup (with `p` prime and `Sylow p G` finite), then
it is `p`-normal. -/
theorem IsPNormal.of_isMulCommutative_sylow [Fact p.Prime] [Finite (Sylow p G)] (P : Sylow p G)
    [hP : IsMulCommutative (P : Subgroup G)] : IsPNormal p G := by
  rw [isPNormal_iff_of_sylow P]
  intro Q hle
  rw [(Subgroup.map_subtype_center_eq_self_iff (P : Subgroup G)).mpr hP] at hle
  have hPQ : (P : Subgroup G) = (Q : Subgroup G) :=
    (P.maximal_isPGroup.eq_of_ge Q.isPGroup hle).symm
  rw [Sylow.ext hPQ]

/-- If a finite Sylow `p`-subgroup `P` has cardinality at most `p ^ 2` (with `p` prime and
`Sylow p G` finite), then `P` is commutative and `G` is `p`-normal. -/
theorem IsPNormal.of_card_sylow_le_prime_sq [hp : Fact p.Prime] [Finite (Sylow p G)] (P : Sylow p G)
    [Finite (P : Subgroup G)] (hP : Nat.card (P : Subgroup G) ≤ p ^ 2) : IsPNormal p G := by
  obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
  have hk_le : k ≤ 2 := by
    rw [hk] at hP
    exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hP
  have hcomm : IsMulCommutative (P : Subgroup G) := by
    interval_cases k
    · rw [pow_zero] at hk
      have : Subsingleton (P : Subgroup G) := (Nat.card_eq_one_iff_unique.mp hk).1
      infer_instance
    · rw [pow_one] at hk
      have : IsCyclic (P : Subgroup G) := isCyclic_of_prime_card hk
      infer_instance
    · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq hk
  exact IsPNormal.of_isMulCommutative_sylow P

/-- If the cardinality of a finite Sylow `p`-subgroup `P` divides `p ^ 2` (with `p` prime and
`Sylow p G` finite), then `G` is `p`-normal. -/
theorem IsPNormal.of_card_sylow_dvd_prime_sq [hp : Fact p.Prime] [Finite (Sylow p G)]
    (P : Sylow p G) [Finite (P : Subgroup G)] (hP : Nat.card (P : Subgroup G) ∣ p ^ 2) :
    IsPNormal p G :=
  IsPNormal.of_card_sylow_le_prime_sq P (Nat.le_of_dvd (pow_pos hp.out.pos 2) hP)

/-- If `p ^ 3` does not divide `Nat.card G` (with `p` prime), then `G` is finite and `p`-normal. -/
theorem IsPNormal.of_not_prime_cube_dvd_card [hp : Fact p.Prime] (hG : ¬ p ^ 3 ∣ Nat.card G) :
    IsPNormal p G := by
  have hne : Nat.card G ≠ 0 := fun h0 ↦ hG (h0 ▸ dvd_zero _)
  have : Finite G := Nat.finite_of_card_ne_zero hne
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  have hfac : (Nat.card G).factorization p ≤ 2 := by
    by_contra hgt
    push Not at hgt
    exact hG ((hp.out.pow_dvd_iff_le_factorization hne).mpr hgt)
  refine IsPNormal.of_card_sylow_le_prime_sq P ?_
  rw [P.card_eq_multiplicity]
  exact Nat.pow_le_pow_right hp.out.pos hfac

/-- If a prime `p` does not divide `Nat.card G`, then `G` is finite and `p`-normal. -/
theorem IsPNormal.of_not_dvd_card [Fact p.Prime] (hG : ¬ p ∣ Nat.card G) : IsPNormal p G :=
  IsPNormal.of_not_prime_cube_dvd_card fun h3 ↦ hG ((dvd_pow_self p (by decide : 3 ≠ 0)).trans h3)

end Criteria

/-- Every `CommGroup` is `p`-normal for every `p : ℕ`. -/
theorem IsPNormal.of_commGroup {p : ℕ} {G : Type*} [CommGroup G] : IsPNormal p G :=
  IsPNormal.of_isMulCommutative

/-! ### 5. Positive and negative `[Nontrivial]` witnesses -/

section Witnesses

private lemma dihedralZero_r_eq_zero_of_mem_sylow {p : ℕ} [hp : Fact p.Prime]
    (P : Sylow p (DihedralGroup 0)) {i : ZMod 0} (hi : DihedralGroup.r i ∈ (P : Subgroup _)) :
    i = 0 := by
  obtain ⟨k, hk⟩ := P.isPGroup ⟨DihedralGroup.r i, hi⟩
  have hpow : (DihedralGroup.r i : DihedralGroup 0) ^ p ^ k = DihedralGroup.r 0 :=
    congrArg Subtype.val hk
  rw [DihedralGroup.r_pow] at hpow
  have hmul : i * ((p ^ k : ℕ) : ZMod 0) = 0 := DihedralGroup.r.inj hpow
  let j : ℤ := i
  have hmul' : j * ((p ^ k : ℕ) : ℤ) = 0 := hmul
  have hpk : ((p ^ k : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k hp.out.ne_zero)
  exact (mul_eq_zero.mp hmul').resolve_right hpk

private lemma zmod_eq_zero_or_half_of_two_mul_eq_zero {n : ℕ} [NeZero n] (h4 : 4 ∣ n) {a : ZMod n}
    (h2a : (2 : ZMod n) * a = 0) : a = 0 ∨ a = ((n / 2 : ℕ) : ZMod n) := by
  have h2lt : 2 < n := lt_of_lt_of_le (by decide) (Nat.le_of_dvd (NeZero.pos n) h4)
  have hval : (2 * a.val) % n = 0 := by
    have h := congrArg ZMod.val h2a
    rw [ZMod.val_mul, ZMod.val_zero, ZMod.val_ofNat_of_lt h2lt] at h
    exact h
  have hdvd : n ∣ 2 * a.val := Nat.dvd_of_mod_eq_zero hval
  have hlt : a.val < n := ZMod.val_lt a
  obtain ⟨q, hq⟩ := hdvd
  have hq_lt : q < 2 := by nlinarith
  interval_cases q
  · left
    rw [← ZMod.natCast_zmod_val a]
    have ha0 : a.val = 0 := by omega
    simp [ha0]
  · right
    rw [← ZMod.natCast_zmod_val a]
    have hahalf : a.val = n / 2 := by omega
    simp [hahalf]

private def dihedralRot (n : ℕ) : Subgroup (DihedralGroup n) where
  carrier := Set.range DihedralGroup.r
  one_mem' := ⟨0, rfl⟩
  mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, rfl⟩
  inv_mem' := by rintro _ ⟨i, rfl⟩; exact ⟨-i, rfl⟩

private lemma dihedralRot_normal (n : ℕ) : (dihedralRot n).Normal := by
  constructor
  rintro _ ⟨i, rfl⟩ (g | g)
  · exact ⟨i, by simp [add_comm]⟩
  · exact ⟨-i, by simp [sub_eq_add_neg]⟩

private lemma natCard_dihedralRot {n : ℕ} [NeZero n] : Nat.card (dihedralRot n) = n := by
  have heq : ZMod n ≃ dihedralRot n :=
    Equiv.ofBijective (fun i : ZMod n ↦ (⟨DihedralGroup.r i, ⟨i, rfl⟩⟩ : dihedralRot n))
      ⟨fun _ _ h ↦ DihedralGroup.r.inj (congrArg Subtype.val h),
       fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
  rw [← Nat.card_congr heq, Nat.card_eq_fintype_card, ZMod.card]

private lemma index_dihedralRot {n : ℕ} [NeZero n] : (dihedralRot n).index = 2 := by
  have hmul := (dihedralRot n).index_mul_card
  rw [natCard_dihedralRot, Nat.card_eq_fintype_card, DihedralGroup.card] at hmul
  exact Nat.eq_of_mul_eq_mul_right (NeZero.pos n) hmul

private lemma isPNormal_two_dihedralGroup_of_four_dvd {n : ℕ} (h4 : 4 ∣ n) (hn0 : n ≠ 0) :
    IsPNormal 2 (DihedralGroup n) := by
  have : NeZero n := ⟨hn0⟩
  have h2n : 2 ∣ n := (by decide : 2 ∣ 4).trans h4
  have : (dihedralRot n).Normal := dihedralRot_normal n
  let c : DihedralGroup n := DihedralGroup.r ((n / 2 : ℕ) : ZMod n)
  have hc2 : (2 : ZMod n) * ((n / 2 : ℕ) : ZMod n) = 0 := by
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, Nat.mul_div_cancel' h2n, ZMod.natCast_self]
  have hc_center : c ∈ Subgroup.center (DihedralGroup n) := by
    rw [Subgroup.mem_center_iff]
    rintro (j | j)
    · simp only [c, DihedralGroup.r_mul_r]; congr 1; exact add_comm _ _
    · simp only [c, DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr.injEq]
      have hneg : -((n / 2 : ℕ) : ZMod n) = ((n / 2 : ℕ) : ZMod n) := by
        rw [neg_eq_iff_add_eq_zero, ← two_mul]; exact hc2
      rw [sub_eq_add_neg, hneg]
  have hc_sq : c ^ 2 = 1 := by
    rw [sq, DihedralGroup.r_mul_r, ← two_mul, hc2, DihedralGroup.r_zero]
  have hZ_eq : ∀ P : Sylow 2 (DihedralGroup n),
      (Subgroup.center (P : Subgroup (DihedralGroup n))).map
        (P : Subgroup (DihedralGroup n)).subtype = Subgroup.zpowers c := by
    intro P
    have hPcard : Nat.card (P : Subgroup (DihedralGroup n)) = 2 ^ (2 * n).factorization 2 := by
      rw [P.card_eq_multiplicity, Nat.card_eq_fintype_card, DihedralGroup.card]
    have hcard_ge : 8 ≤ Nat.card (P : Subgroup (DihedralGroup n)) := by
      have h8 : 2 ^ 3 ∣ 2 * n := by obtain ⟨m, rfl⟩ := h4; exact ⟨m, by ring⟩
      have hfac := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mp h8
      rw [hPcard]
      exact (by decide : 8 = 2 ^ 3) ▸ Nat.pow_le_pow_right (by decide) hfac
    have hex_sr : ∃ j : ZMod n, DihedralGroup.sr j ∈ P := by
      by_contra hno
      push Not at hno
      have hP_le_rot : (P : Subgroup (DihedralGroup n)) ≤ dihedralRot n := by
        intro x hx
        cases x with
        | r i => exact ⟨i, rfl⟩
        | sr j => exact (hno j hx).elim
      have hdvd := Subgroup.card_dvd_of_le hP_le_rot
      rw [natCard_dihedralRot, hPcard] at hdvd
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn0).mp hdvd
      have h2n_fac : (2 * n).factorization 2 = n.factorization 2 + 1 := by
        rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_two, add_comm]
      omega
    have hProt_ge :
        4 ≤ Nat.card
          ((P : Subgroup (DihedralGroup n)) ⊓ dihedralRot n : Subgroup (DihedralGroup n)) := by
      have hdvd := (dihedralRot n).relIndex_dvd_index_of_normal (P : Subgroup (DihedralGroup n))
      rw [index_dihedralRot] at hdvd
      have hidx : ((dihedralRot n).subgroupOf (P : Subgroup (DihedralGroup n))).index ≤ 2 :=
        Nat.le_of_dvd (by decide) hdvd
      have hmul := ((dihedralRot n).subgroupOf (P : Subgroup (DihedralGroup n))).index_mul_card
      have heq_card :
          Nat.card ((dihedralRot n).subgroupOf (P : Subgroup (DihedralGroup n))) =
            Nat.card ((P : Subgroup (DihedralGroup n)) ⊓ dihedralRot n :
              Subgroup (DihedralGroup n)) :=
        Nat.card_congr
          { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
            invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [heq_card] at hmul
      nlinarith
    have hex_r : ∃ i : ZMod n, DihedralGroup.r i ∈ P ∧ (2 : ZMod n) * i ≠ 0 := by
      by_contra hno
      push Not at hno
      have hsub : ((P : Subgroup (DihedralGroup n)) ⊓ dihedralRot n : Set (DihedralGroup n)) ⊆
          ({DihedralGroup.r 0, c} : Set (DihedralGroup n)) := by
        rintro x ⟨hxP, i, rfl⟩
        rcases zmod_eq_zero_or_half_of_two_mul_eq_zero h4 (hno i hxP) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hle2 :
          Nat.card ((P : Subgroup (DihedralGroup n)) ⊓ dihedralRot n :
            Subgroup (DihedralGroup n)) ≤ 2 := by
        calc
          Nat.card ((P : Subgroup (DihedralGroup n)) ⊓ dihedralRot n :
              Subgroup (DihedralGroup n)) ≤
              Nat.card ({DihedralGroup.r 0, c} : Set (DihedralGroup n)) :=
            Nat.card_mono (Set.toFinite _) hsub
          _ = ({DihedralGroup.r 0, c} : Set (DihedralGroup n)).ncard := Nat.card_coe_set_eq _
          _ ≤ ({c} : Set (DihedralGroup n)).ncard + 1 := Set.ncard_insert_le _ _
          _ = 2 := by simp
      omega
    refine le_antisymm ?_ ?_
    · intro x hx
      rw [Subgroup.mem_map_subtype_center_iff] at hx
      obtain ⟨j, hjP⟩ := hex_sr
      obtain ⟨i, hiP, h2i⟩ := hex_r
      cases x with
      | sr b =>
        have hcomm := hx.2 (DihedralGroup.r i) hiP
        simp only [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq] at hcomm
        have hzero : (2 : ZMod n) * i = 0 := by
          have : (2 : ZMod n) * i = (b + i) - (b - i) := by ring
          rw [this, hcomm, sub_self]
        exact (h2i hzero).elim
      | r a =>
        have hcomm := hx.2 (DihedralGroup.sr j) hjP
        simp only [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr.injEq] at hcomm
        have h2a : (2 : ZMod n) * a = 0 := by
          have : (2 : ZMod n) * a = (j + a) - (j - a) := by ring
          rw [this, hcomm, sub_self]
        rcases zmod_eq_zero_or_half_of_two_mul_eq_zero h4 h2a with rfl | rfl
        · rw [DihedralGroup.r_zero]; exact Subgroup.one_mem _
        · exact Subgroup.mem_zpowers c
    · rw [Subgroup.zpowers_le, Subgroup.mem_map_subtype_center_iff]
      have hcz_norm : (Subgroup.zpowers c).Normal :=
        Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hc_center)
      have hcz_p : IsPGroup 2 (Subgroup.zpowers c) :=
        IsPGroup.of_card_dvd_pow (n := 1) (by
          rw [Nat.card_zpowers, pow_one]; exact orderOf_dvd_of_pow_eq_one hc_sq)
      exact ⟨hcz_p.le_sylow_of_normal P (Subgroup.mem_zpowers c),
        fun y _ ↦ Subgroup.mem_center_iff.mp hc_center y⟩
  intro P Q _
  rw [hZ_eq P, hZ_eq Q]

/-- The symmetric group `S₃` is `2`-normal. -/
theorem isPNormal_two_perm_fin_three : IsPNormal 2 (Equiv.Perm (Fin 3)) :=
  IsPNormal.of_not_prime_cube_dvd_card (by
    rw [Nat.card_perm, Nat.card_fin]
    decide)

/-- The symmetric group `S₃` is `3`-normal. -/
theorem isPNormal_three_perm_fin_three : IsPNormal 3 (Equiv.Perm (Fin 3)) :=
  IsPNormal.of_not_prime_cube_dvd_card (by
    rw [Nat.card_perm, Nat.card_fin]
    decide)

/-- The alternating group `A₄` is `2`-normal. -/
theorem isPNormal_two_alternatingGroup_fin_four : IsPNormal 2 (alternatingGroup (Fin 4)) :=
  IsPNormal.of_not_prime_cube_dvd_card (by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide)

/-- The alternating group `A₄` is `3`-normal. -/
theorem isPNormal_three_alternatingGroup_fin_four : IsPNormal 3 (alternatingGroup (Fin 4)) :=
  IsPNormal.of_not_prime_cube_dvd_card (by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide)

/-- Every dihedral group `DihedralGroup n` (including the infinite dihedral group `n = 0`) is
`p`-normal for every prime `p`. -/
theorem isPNormal_dihedralGroup (p n : ℕ) [hp : Fact p.Prime] :
    IsPNormal p (DihedralGroup n) := by
  by_cases hn0 : n = 0
  · subst hn0
    refine IsPNormal.of_forall_isMulCommutative_sylow fun P ↦ ?_
    refine ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ?_⟩⟩
    simp only [Subgroup.coe_mul]
    cases a with
    | r i =>
      rw [dihedralZero_r_eq_zero_of_mem_sylow P ha, DihedralGroup.r_zero, one_mul, mul_one]
    | sr i =>
      cases b with
      | r j =>
        rw [dihedralZero_r_eq_zero_of_mem_sylow P hb, DihedralGroup.r_zero, one_mul, mul_one]
      | sr j =>
        have hab : DihedralGroup.r (j - i) ∈ (P : Subgroup (DihedralGroup 0)) := by
          simpa only [DihedralGroup.sr_mul_sr] using
            (P : Subgroup (DihedralGroup 0)).mul_mem ha hb
        have hji : j = i := sub_eq_zero.mp (dihedralZero_r_eq_zero_of_mem_sylow P hab)
        subst hji
        rfl
  · have : NeZero n := ⟨hn0⟩
    by_cases hp2 : p = 2
    · subst hp2
      by_cases h4 : 4 ∣ n
      · exact isPNormal_two_dihedralGroup_of_four_dvd h4 hn0
      · refine IsPNormal.of_not_prime_cube_dvd_card ?_
        rw [Nat.card_eq_fintype_card, DihedralGroup.card]
        intro h8
        apply h4
        obtain ⟨m, hm⟩ := h8
        exact ⟨m, by omega⟩
    · refine IsPNormal.of_forall_isMulCommutative_sylow fun P ↦ ?_
      refine ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ?_⟩⟩
      simp only [Subgroup.coe_mul]
      have hrot : ∀ x ∈ (P : Subgroup (DihedralGroup n)), ∃ i : ZMod n, x = DihedralGroup.r i := by
        intro x hx
        cases x with
        | r i => exact ⟨i, rfl⟩
        | sr i =>
          obtain ⟨k, hk⟩ := P.isPGroup ⟨DihedralGroup.sr i, hx⟩
          have hpow : (DihedralGroup.sr i : DihedralGroup n) ^ p ^ k = 1 :=
            congrArg Subtype.val hk
          have hodd : Odd (p ^ k) := (hp.out.odd_of_ne_two hp2).pow
          obtain ⟨m, hm⟩ := hodd
          have hsr2 : (DihedralGroup.sr i : DihedralGroup n) ^ 2 = 1 := by
            rw [sq, DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.r_zero]
          rw [hm, pow_add, pow_mul, pow_one, hsr2, one_pow, one_mul, DihedralGroup.one_def] at hpow
          exact nomatch hpow
      obtain ⟨i, rfl⟩ := hrot a ha
      obtain ⟨j, rfl⟩ := hrot b hb
      simp only [DihedralGroup.r_mul_r]
      congr 1
      exact add_comm i j

/-- The symmetric group `S₄` is **not** `2`-normal: the centralizers of `(0 2)(1 3)` and
`(0 1)(2 3)` are Sylow `2`-subgroups `P, Q` of `S₄` with `Z(P) = {1, (0 2)(1 3)} ≤ Q`, yet
`(0 2)(1 3) ∉ Z(Q)` because it fails to commute with `(0 1) ∈ Q`. -/
theorem not_isPNormal_two_perm_fin_four : ¬ IsPNormal 2 (Equiv.Perm (Fin 4)) := by
  let z₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let z₂ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let H₁ : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.centralizer {z₁}
  let H₂ : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.centralizer {z₂}
  have hfac : (Nat.card (Equiv.Perm (Fin 4))).factorization 2 = 3 := by
    have hcard : Nat.card (Equiv.Perm (Fin 4)) = 2 ^ 3 * 3 := by
      rw [Nat.card_perm, Nat.card_fin]; decide
    rw [hcard, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.Prime.factorization Nat.prime_three, Finsupp.single_eq_of_ne (by decide), add_zero]
  have hcard₁ : Nat.card H₁ = 2 ^ (Nat.card (Equiv.Perm (Fin 4))).factorization 2 := by
    rw [hfac, Nat.card_congr (show H₁ ≃ {x : Equiv.Perm (Fin 4) // z₁ * x = x * z₁} from
      Equiv.subtypeEquivRight fun x ↦ by simp [H₁, Subgroup.mem_centralizer_iff]),
      Nat.card_eq_fintype_card]
    decide
  have hcard₂ : Nat.card H₂ = 2 ^ (Nat.card (Equiv.Perm (Fin 4))).factorization 2 := by
    rw [hfac, Nat.card_congr (show H₂ ≃ {x : Equiv.Perm (Fin 4) // z₂ * x = x * z₂} from
      Equiv.subtypeEquivRight fun x ↦ by simp [H₂, Subgroup.mem_centralizer_iff]),
      Nat.card_eq_fintype_card]
    decide
  let P : Sylow 2 (Equiv.Perm (Fin 4)) := Sylow.ofCard H₁ hcard₁
  let Q : Sylow 2 (Equiv.Perm (Fin 4)) := Sylow.ofCard H₂ hcard₂
  have hmem₁ : ∀ x, x ∈ (P : Subgroup (Equiv.Perm (Fin 4))) ↔ z₁ * x = x * z₁ := fun x ↦ by
    simp only [P, Sylow.coe_ofCard, H₁, Subgroup.mem_centralizer_iff,
      Set.mem_singleton_iff, forall_eq]
  have hmem₂ : ∀ x, x ∈ (Q : Subgroup (Equiv.Perm (Fin 4))) ↔ z₂ * x = x * z₂ := fun x ↦ by
    simp only [Q, Sylow.coe_ofCard, H₂, Subgroup.mem_centralizer_iff,
      Set.mem_singleton_iff, forall_eq]
  intro hnorm
  have hZP_le_Q :
      (Subgroup.center (P : Subgroup (Equiv.Perm (Fin 4)))).map
        (P : Subgroup (Equiv.Perm (Fin 4))).subtype ≤ (Q : Subgroup (Equiv.Perm (Fin 4))) := by
    intro x hx
    rw [Subgroup.mem_map_subtype_center_iff] at hx
    rw [hmem₂]
    have hdec : ∀ x : Equiv.Perm (Fin 4),
        (z₁ * x = x * z₁ ∧ ∀ y : Equiv.Perm (Fin 4), z₁ * y = y * z₁ → y * x = x * y) →
        z₂ * x = x * z₂ := by decide
    exact hdec x ⟨(hmem₁ x).mp hx.1, fun y hy ↦ hx.2 y ((hmem₁ y).mpr hy)⟩
  have hZeq := hnorm P Q hZP_le_Q
  have hz₁_mem_ZP : z₁ ∈ (Subgroup.center (P : Subgroup (Equiv.Perm (Fin 4)))).map
      (P : Subgroup (Equiv.Perm (Fin 4))).subtype := by
    rw [Subgroup.mem_map_subtype_center_iff]
    exact ⟨(hmem₁ z₁).mpr rfl, fun y hy ↦ ((hmem₁ y).mp hy).symm⟩
  rw [hZeq, Subgroup.mem_map_subtype_center_iff] at hz₁_mem_ZP
  have hswap_mem_Q : Equiv.swap (0 : Fin 4) 1 ∈ (Q : Subgroup (Equiv.Perm (Fin 4))) :=
    (hmem₂ _).mpr (by decide)
  have hne : Equiv.swap (0 : Fin 4) 1 * z₁ ≠ z₁ * Equiv.swap (0 : Fin 4) 1 := by decide
  exact hne (hz₁_mem_ZP.2 (Equiv.swap 0 1) hswap_mem_Q)

end Witnesses

end Group
