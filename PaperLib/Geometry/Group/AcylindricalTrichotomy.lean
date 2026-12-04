module

public import PaperLib.Geometry.Group.AcylindricalBoundary
public import PaperLib.Geometry.Group.CayleyAction

import PaperLib.Geometry.Group.AcylindricalBoundaryRay
import TauCeti.GroupTheory.LyndonLength.FreeGroup
import TauCeti.Topology.MetricSpace.IsometricSMul

/-!
# Osin's Acylindrical Classification Trichotomy and Acylindrically Hyperbolic Groups

This module establishes Osin's classification trichotomy for acylindrical isometric group actions on
arbitrary (possibly non-proper) Gromov hyperbolic geodesic pseudometric spaces $(X, d)$, together
with its core consequences for acylindrically hyperbolic groups:

- **Infinitely many pairwise independent loxodromic elements**
  (`MulAction.IsAcylindrical.pairwise_disjoint_boundaryFixSet_conj_pow`,
  `MulAction.IsAcylindrical.exists_pairwise_independent_loxodromic`): from a single pair of
  independent loxodromic elements $a, b \in G$, the conjugates $b^n a b^{-n}$ ($n \in \mathbb{N}$)
  form an infinite family of pairwise independent loxodromic elements.
- **Characterization of non-elementarity**
  (`MulAction.IsAcylindrical.isNonelementary_iff_exists_independent_loxodromic`,
  `MulAction.IsAcylindrical.isNonelementary_iff_exists_pairwise_independent_loxodromic`,
  `MulAction.IsAcylindrical.isNonelementary_iff_not_isBounded_and_not_isVirtuallyCyclic`): an
  acylindrical action is non-elementary if and only if it admits two (equivalently, infinitely many
  pairwise) independent loxodromic elements, if and only if it has unbounded orbits and $G$ is not
  virtually cyclic.
- **Osin's classification trichotomy** (`MulAction.IsAcylindrical.osin_trichotomy`): every
  acylindrical isometric action $G \curvearrowright X$ on a Gromov hyperbolic geodesic space falls
  into exactly one of three regimes: bounded orbits, $G$ is virtually cyclic and contains a
  loxodromic element, or $G$ contains infinitely many pairwise independent loxodromic elements.
- **Structural consequences for acylindrically hyperbolic groups**
  (`Group.IsAcylindricallyHyperbolic.not_isVirtuallyCyclic`,
  `Group.not_isAcylindricallyHyperbolic_of_isMulCommutative`,
  `Group.not_isAcylindricallyHyperbolic_of_mem_center_of_not_isOfFinOrder`,
  `Group.IsAcylindricallyHyperbolic.exists_countable_subgroup_containing`,
  `Group.IsAcylindricallyHyperbolic.exists_maximal_finite_normal`,
  `Group.IsAcylindricallyHyperbolic.existsUnique_maximal_finite_normal`): no acylindrically
  hyperbolic group is virtually cyclic, commutative, or contains a central element of infinite
  order; every finite subset embeds in a countable acylindrically hyperbolic subgroup; and every
  acylindrically hyperbolic group admits a unique maximal finite normal subgroup.
- **Concrete witnesses** (`Group.hasHyperbolicAcylindricalCayley_freeGroup_fin`,
  `Group.isAcylindricallyHyperbolic_freeGroup_fin`, `Group.not_isVirtuallyCyclic_freeGroup_fin_two`,
  `Group.not_isAcylindricallyHyperbolic_int`,
  `Group.exists_acylindrical_pairwise_independent_loxodromic_freeGroup_fin_two`,
  `MulAction.osin_trichotomy_witness_int_real`): separation on the nontrivial groups
  `FreeGroup (Fin n)` ($n \ge 2$) and `Multiplicative ℤ`.

## Main declarations

- `MulAction.isBounded_orbit_iff`, `MulAction.not_isBounded_orbit_of_isLoxodromic`
- `MulAction.not_isVirtuallyCyclic_of_exists_independent_loxodromic`
- `MulAction.IsAcylindrical.pairwise_disjoint_boundaryFixSet_conj_pow`,
  `MulAction.IsAcylindrical.exists_pairwise_independent_loxodromic`
- `MulAction.IsAcylindrical.isNonelementary_iff_exists_independent_loxodromic`,
  `MulAction.IsAcylindrical.isNonelementary_iff_exists_pairwise_independent_loxodromic`,
  `MulAction.IsAcylindrical.osin_trichotomy`,
  `MulAction.IsAcylindrical.isNonelementary_iff_not_isBounded_and_not_isVirtuallyCyclic`
- `Group.IsAcylindricallyHyperbolic.not_isVirtuallyCyclic`,
  `Group.not_isAcylindricallyHyperbolic_of_isMulCommutative`,
  `Group.not_isAcylindricallyHyperbolic_of_mem_center_of_not_isOfFinOrder`,
  `Group.IsAcylindricallyHyperbolic.exists_countable_subgroup_containing`,
  `Group.IsAcylindricallyHyperbolic.exists_maximal_finite_normal`,
  `Group.IsAcylindricallyHyperbolic.existsUnique_maximal_finite_normal`
- `Group.hasHyperbolicAcylindricalCayley_freeGroup_fin`,
  `Group.isAcylindricallyHyperbolic_freeGroup_fin`,
  `Group.not_isVirtuallyCyclic_freeGroup_fin_two`,
  `Group.not_isAcylindricallyHyperbolic_int`,
  `Group.exists_acylindrical_pairwise_independent_loxodromic_freeGroup_fin_two`,
  `MulAction.osin_trichotomy_witness_int_real`
-/

@[expose] public section

open Filter Set Topology
open scoped Pointwise

universe u

namespace MulAction

/-! ### Orbit Boundedness and Virtual Cyclicity Obstructions -/

section BasicObstructions

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

/-- For an isometric group action, boundedness of an orbit `G • x` is independent of the choice of
basepoint `x`. -/
theorem isBounded_orbit_iff (x y : X) :
    Bornology.IsBounded (Set.range fun g : G ↦ g • x) ↔
      Bornology.IsBounded (Set.range fun g : G ↦ g • y) := by
  suffices h : ∀ a b : X,
      Bornology.IsBounded (Set.range fun g : G ↦ g • a) →
      Bornology.IsBounded (Set.range fun g : G ↦ g • b) from
    ⟨h x y, h y x⟩
  intro a b ha
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall a).mp ha
  refine (Metric.isBounded_iff_subset_closedBall b).mpr ⟨R + 2 * dist a b, ?_⟩
  rintro _ ⟨g, rfl⟩
  rw [Metric.mem_closedBall]
  have hga : dist (g • a) a ≤ R := Metric.mem_closedBall.mp (hR ⟨g, rfl⟩)
  have h1 : dist (g • b) (g • a) = dist b a := dist_smul g b a
  linarith [dist_triangle4 (g • b) (g • a) a b, dist_comm b a]

/-- An isometric group action containing a loxodromic element has unbounded orbits at every
basepoint. -/
theorem not_isBounded_orbit_of_isLoxodromic (o : X) {g : G} (hg : IsLoxodromic X g) :
    ¬ Bornology.IsBounded (Set.range fun h : G ↦ h • o) := by
  intro hbdd
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall o).mp hbdd
  have hpos : 0 < stableTranslationLength o g := hg.stableTranslationLength_pos o
  obtain ⟨n, hn⟩ := exists_nat_gt (R / stableTranslationLength o g)
  have hlt : R < (n : ℝ) * stableTranslationLength o g := (div_lt_iff₀ hpos).mp hn
  have hle : (n : ℝ) * stableTranslationLength o g ≤ dist o ((g ^ n) • o) :=
    mul_stableTranslationLength_le_dist_pow o g n
  have hmem : dist ((g ^ n) • o) o ≤ R := Metric.mem_closedBall.mp (hR ⟨g ^ n, rfl⟩)
  rw [dist_comm] at hmem
  linarith

end BasicObstructions

section VirtuallyCyclicObstruction

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]
  [MulAction G X] [IsIsometricSMul G X] [Metric.IsGromovHyperbolic X]

omit [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X] [MulAction G X] [IsIsometricSMul G X]
  [Metric.IsGromovHyperbolic X] in
private lemma exists_pos_pow_mem_of_finiteIndex (C : Subgroup G) [C.FiniteIndex] (x : G) :
    ∃ k : ℕ, 0 < k ∧ x ^ k ∈ C := by
  have : Finite (G ⧸ C) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨i, j, hij, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ (QuotientGroup.mk (x ^ n) : G ⧸ C))
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
  have hmem : (x ^ i)⁻¹ * x ^ j ∈ C := QuotientGroup.eq.mp heq
  have hpow : (x ^ i)⁻¹ * x ^ j = x ^ (j - i) := by
    have hj : j = i + (j - i) := (Nat.add_sub_cancel' hlt.le).symm
    conv_lhs => rw [hj, pow_add, inv_mul_cancel_left]
  rwa [hpow] at hmem

/-- Any group acting by isometries on a Gromov hyperbolic geodesic space with two independent
loxodromic elements cannot be virtually cyclic. -/
theorem not_isVirtuallyCyclic_of_exists_independent_loxodromic {o : X} {g h : G}
    (hg : IsLoxodromic X g) (hh : IsLoxodromic X h)
    (hdisj : Disjoint (boundaryFixSet o g) (boundaryFixSet o h)) :
    ¬ Group.IsVirtuallyCyclic G := by
  intro hvc
  obtain ⟨C, hcyc, hfi⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex G
  obtain ⟨m, hm_pos, hm_mem⟩ := exists_pos_pow_mem_of_finiteIndex C g
  obtain ⟨n, hn_pos, hn_mem⟩ := exists_pos_pow_mem_of_finiteIndex C h
  obtain ⟨z, hz⟩ := hcyc
  obtain ⟨a, ha⟩ := hz ⟨g ^ m, hm_mem⟩
  obtain ⟨b, hb⟩ := hz ⟨h ^ n, hn_mem⟩
  have ha_val : (z : G) ^ a = g ^ m := by
    have := congrArg Subtype.val ha
    simpa only [Subgroup.coe_zpow] using this
  have hb_val : (z : G) ^ b = h ^ n := by
    have := congrArg Subtype.val hb
    simpa only [Subgroup.coe_zpow] using this
  have ha_ne : a ≠ 0 := by
    rintro rfl
    rw [zpow_zero] at ha_val
    exact hg.not_isOfFinOrder (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm_pos, ha_val.symm⟩)
  have hb_ne : b ≠ 0 := by
    rintro rfl
    rw [zpow_zero] at hb_val
    exact hh.not_isOfFinOrder (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn_pos, hb_val.symm⟩)
  have hpow_eq : g ^ ((m : ℤ) * b) = h ^ ((n : ℤ) * a) := by
    calc g ^ ((m : ℤ) * b)
        = (g ^ (m : ℤ)) ^ b := by rw [zpow_mul]
      _ = ((z : G) ^ a) ^ b := by rw [zpow_natCast, ha_val]
      _ = (z : G) ^ (a * b) := by rw [← zpow_mul]
      _ = (z : G) ^ (b * a) := by rw [mul_comm]
      _ = ((z : G) ^ b) ^ a := by rw [zpow_mul]
      _ = (h ^ (n : ℤ)) ^ a := by rw [hb_val, zpow_natCast]
      _ = h ^ ((n : ℤ) * a) := by rw [← zpow_mul]
  have hmb_ne : (m : ℤ) * b ≠ 0 := mul_ne_zero (Int.natCast_ne_zero.mpr hm_pos.ne') hb_ne
  have hna_ne : (n : ℤ) * a ≠ 0 := mul_ne_zero (Int.natCast_ne_zero.mpr hn_pos.ne') ha_ne
  have hfix_eq : boundaryFixSet o g = boundaryFixSet o h := by
    rw [← boundaryFixSet_zpow_of_ne_zero hg o hmb_ne,
      ← boundaryFixSet_zpow_of_ne_zero hh o hna_ne, hpow_eq]
  exact hdisj.le_bot ⟨hg.smul_posFix o, hfix_eq ▸ hg.smul_posFix o⟩

end VirtuallyCyclicObstruction

/-! ### Pairwise Independent Loxodromics and Osin's Trichotomy -/

section Trichotomy

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]
  [MulAction G X] [IsIsometricSMul G X] [Metric.IsGromovHyperbolic X]

/-- Given two independent loxodromic elements $a, b \in G$ for an acylindrical isometric action on
a Gromov hyperbolic geodesic space, the conjugates $b^n a b^{-n}$ ($n \in \mathbb{N}$) have
pairwise disjoint boundary fixed-point sets. -/
theorem IsAcylindrical.pairwise_disjoint_boundaryFixSet_conj_pow [IsAcylindrical G X] (o : X)
    {a b : G} (ha : IsLoxodromic X a) (hb : IsLoxodromic X b)
    (hdisj : Disjoint (boundaryFixSet o a) (boundaryFixSet o b)) :
    Pairwise fun i j : ℕ ↦
      Disjoint (boundaryFixSet o (b ^ i * a * (b ^ i)⁻¹))
        (boundaryFixSet o (b ^ j * a * (b ^ j)⁻¹)) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  have hai : IsLoxodromic X (b ^ i * a * (b ^ i)⁻¹) := ha.conj (b ^ i)
  have haj : IsLoxodromic X (b ^ j * a * (b ^ j)⁻¹) := ha.conj (b ^ j)
  rcases IsAcylindrical.boundaryFixSet_disjoint_or_eq o hai haj with h | heq
  · exact h
  · exfalso
    set k : ℕ := j - i
    have hk_pos : 0 < k := Nat.sub_pos_of_lt hlt
    have hj_eq : b ^ j = b ^ k * b ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hlt.le]
    have hstab_set : (b ^ k) • boundaryFixSet o (b ^ i * a * (b ^ i)⁻¹) =
        boundaryFixSet o (b ^ i * a * (b ^ i)⁻¹) := by
      conv_lhs =>
        rw [boundaryFixSet_conj, ← mul_smul, ← hj_eq, ← boundaryFixSet_conj, ← heq]
    set p : Metric.GromovBoundary o := hai.posFix o
    set q : Metric.GromovBoundary o := hai.negFix o
    have hmem_pair : b ^ k ∈ pairStabilizer G o p q := by
      rw [mem_pairStabilizer_iff, ← hai.boundaryFixSet_eq_pair o]
      exact hstab_set
    have hsq_fix : ((b ^ k) ^ 2) • p = p := by
      rw [sq, mul_smul]
      rcases mem_pairStabilizer_iff_or.mp hmem_pair with ⟨hp, _⟩ | ⟨hp, hq⟩
      · rw [hp, hp]
      · rw [hp, hq]
    have h2k_ne : ((2 * k : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
    have hp_in_b : p ∈ boundaryFixSet o b := by
      rw [← boundaryFixSet_zpow_of_ne_zero hb o h2k_ne, mem_boundaryFixSet_iff, zpow_natCast,
        mul_comm 2 k, pow_mul]
      exact hsq_fix
    have hp_eq : p = (b ^ i) • ha.posFix o := ha.posFix_conj o (b ^ i)
    have ha_in_b : ha.posFix o ∈ boundaryFixSet o b := by
      rw [mem_boundaryFixSet_iff] at hp_in_b ⊢
      rw [hp_eq] at hp_in_b
      have hcomm : b * b ^ i = b ^ i * b := (Commute.pow_right rfl i).eq
      have h1 : (b ^ i) • (b • ha.posFix o) = (b ^ i) • ha.posFix o := by
        rw [← mul_smul, ← hcomm, mul_smul, hp_in_b]
      exact smul_left_cancel (b ^ i) h1
    exact hdisj.le_bot ⟨ha.smul_posFix o, ha_in_b⟩

/-- From any pair of independent loxodromic elements in an acylindrical isometric action on a
Gromov hyperbolic geodesic space, there exists an infinite sequence of pairwise independent
loxodromic elements. -/
theorem IsAcylindrical.exists_pairwise_independent_loxodromic [IsAcylindrical G X] (o : X)
    {a b : G} (ha : IsLoxodromic X a) (hb : IsLoxodromic X b)
    (hdisj : Disjoint (boundaryFixSet o a) (boundaryFixSet o b)) :
    ∃ f : ℕ → G, (∀ n, IsLoxodromic X (f n)) ∧
      Pairwise fun i j ↦ Disjoint (boundaryFixSet o (f i)) (boundaryFixSet o (f j)) :=
  ⟨fun n ↦ b ^ n * a * (b ^ n)⁻¹, fun n ↦ ha.conj (b ^ n),
    IsAcylindrical.pairwise_disjoint_boundaryFixSet_conj_pow o ha hb hdisj⟩

/-- An acylindrical isometric action on a Gromov hyperbolic geodesic space is non-elementary if
and only if $G$ contains two independent loxodromic elements. -/
theorem IsAcylindrical.isNonelementary_iff_exists_independent_loxodromic [IsAcylindrical G X]
    (o : X) :
    PaperLib.MulAction.IsNonelementary G o ↔
      ∃ g h : G, IsLoxodromic X g ∧ IsLoxodromic X h ∧
        Disjoint (boundaryFixSet o g) (boundaryFixSet o h) := by
  refine ⟨PaperLib.MulAction.IsAcylindrical.exists_independent_loxodromic, ?_⟩
  rintro ⟨a, b, ha, hb, hdisj⟩
  have hpw := IsAcylindrical.pairwise_disjoint_boundaryFixSet_conj_pow o ha hb hdisj
  let φ : ℕ → Metric.GromovBoundary o := fun n ↦ (ha.conj (b ^ n)).posFix o
  have hinj : Function.Injective φ := by
    intro i j hij
    dsimp only [φ] at hij
    by_contra hne
    exact (hpw hne).le_bot
      ⟨(ha.conj (b ^ i)).smul_posFix o, hij ▸ (ha.conj (b ^ j)).smul_posFix o⟩
  rw [PaperLib.MulAction.isNonelementary_iff]
  exact (Set.infinite_range_of_injective hinj).mono
    (Set.range_subset_iff.mpr fun n ↦ (ha.conj (b ^ n)).posFix_mem_limitSet o)

/-- An acylindrical isometric action on a Gromov hyperbolic geodesic space is non-elementary if
and only if $G$ admits an infinite sequence of pairwise independent loxodromic elements. -/
theorem IsAcylindrical.isNonelementary_iff_exists_pairwise_independent_loxodromic
    [IsAcylindrical G X] (o : X) :
    PaperLib.MulAction.IsNonelementary G o ↔
      ∃ f : ℕ → G, (∀ n, IsLoxodromic X (f n)) ∧
        Pairwise fun i j ↦ Disjoint (boundaryFixSet o (f i)) (boundaryFixSet o (f j)) := by
  rw [IsAcylindrical.isNonelementary_iff_exists_independent_loxodromic]
  refine ⟨fun ⟨a, b, ha, hb, hdisj⟩ ↦
      IsAcylindrical.exists_pairwise_independent_loxodromic o ha hb hdisj,
    fun ⟨f, hf, hpw⟩ ↦ ⟨f 0, f 1, hf 0, hf 1, hpw zero_ne_one⟩⟩

/-- **Osin's Acylindrical Classification Trichotomy**: for any acylindrical isometric action of a
group $G$ on a Gromov hyperbolic geodesic pseudometric space $X$ with basepoint $o \in X$, either:
1. the orbit $G \cdot o$ (equivalently every $G$-orbit) is bounded; or
2. $G$ is virtually cyclic and contains a loxodromic element; or
3. $G$ contains infinitely many pairwise independent loxodromic elements. -/
theorem IsAcylindrical.osin_trichotomy [IsAcylindrical G X] (o : X) :
    Bornology.IsBounded (Set.range fun g : G ↦ g • o) ∨
      (Group.IsVirtuallyCyclic G ∧ ∃ g : G, IsLoxodromic X g) ∨
      ∃ f : ℕ → G, (∀ n, IsLoxodromic X (f n)) ∧
        Pairwise fun i j ↦ Disjoint (boundaryFixSet o (f i)) (boundaryFixSet o (f j)) := by
  by_cases hlox : ∃ g : G, IsLoxodromic X g
  · obtain ⟨g, hg⟩ := hlox
    by_cases hind : ∃ h : G, IsLoxodromic X h ∧
        Disjoint (boundaryFixSet o g) (boundaryFixSet o h)
    · obtain ⟨h, hh, hdisj⟩ := hind
      exact Or.inr (Or.inr (IsAcylindrical.exists_pairwise_independent_loxodromic o hg hh hdisj))
    · push Not at hind
      have htop : pairStabilizer G o (hg.posFix o) (hg.negFix o) = ⊤ := by
        rw [eq_top_iff]
        intro k _
        have hnotdisj := hind (k * g * k⁻¹) (hg.conj k)
        rcases IsAcylindrical.boundaryFixSet_disjoint_or_eq o hg (hg.conj k) with hdisj | heq
        · exact absurd hdisj hnotdisj
        · rw [mem_pairStabilizer_iff, ← hg.boundaryFixSet_eq_pair o, ← boundaryFixSet_conj]
          exact heq.symm
      rcases IsAcylindrical.pairStabilizer_virtuallyCyclic_or_finite (G := G)
          (hg.posFix_ne_negFix o) with ⟨hvc, _⟩ | hfin
      · let e : pairStabilizer G o (hg.posFix o) (hg.negFix o) ≃* G :=
          (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
        exact Or.inr (Or.inl ⟨Group.IsVirtuallyCyclic.of_surjective e.toMonoidHom e.surjective,
          g, hg⟩)
      · let e : pairStabilizer G o (hg.posFix o) (hg.negFix o) ≃* G :=
          (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
        have hGfin : Finite G := Finite.of_equiv _ e.toEquiv
        exact absurd (isOfFinOrder_of_finite g) hg.not_isOfFinOrder
  · push Not at hlox
    exact Or.inl (IsAcylindrical.isBounded_orbit_of_forall_not_isLoxodromic o hlox)

/-- An acylindrical isometric action on a Gromov hyperbolic geodesic space is non-elementary if and
only if its orbits are unbounded and the acting group is not virtually cyclic. -/
theorem IsAcylindrical.isNonelementary_iff_not_isBounded_and_not_isVirtuallyCyclic
    [IsAcylindrical G X] (o : X) :
    PaperLib.MulAction.IsNonelementary G o ↔
      ¬ Bornology.IsBounded (Set.range fun g : G ↦ g • o) ∧
        ¬ Group.IsVirtuallyCyclic G := by
  rw [IsAcylindrical.isNonelementary_iff_exists_independent_loxodromic]
  refine ⟨fun ⟨g, h, hg, hh, hdisj⟩ ↦
      ⟨not_isBounded_orbit_of_isLoxodromic o hg,
       not_isVirtuallyCyclic_of_exists_independent_loxodromic hg hh hdisj⟩,
    fun ⟨hunbdd, hnvc⟩ ↦ ?_⟩
  rcases IsAcylindrical.osin_trichotomy (G := G) o with hbdd | ⟨hvc, _⟩ | ⟨f, hf, hpw⟩
  · exact absurd hbdd hunbdd
  · exact absurd hvc hnvc
  · exact ⟨f 0, f 1, hf 0, hf 1, hpw zero_ne_one⟩

end Trichotomy

end MulAction

/-! ### Structural Properties of Acylindrically Hyperbolic Groups -/

namespace Group

section AcylindricallyHyperbolicStructure

private lemma countable_subgroup_closure {G : Type u} [Group G] {s : Set G} (hs : s.Countable) :
    Countable (Subgroup.closure s) := by
  have : Countable s := hs.to_subtype
  have hsurj : Function.Surjective
      (fun l : List (s × Bool) ↦ (⟨FreeGroup.lift ((↑) : s → G) (FreeGroup.mk l),
        by rw [FreeGroup.closure_eq_range]; exact ⟨FreeGroup.mk l, rfl⟩⟩ :
          Subgroup.closure s)) := by
    rintro ⟨x, hx⟩
    rw [FreeGroup.closure_eq_range] at hx
    obtain ⟨w, rfl⟩ := hx
    obtain ⟨l, rfl⟩ := Quot.exists_rep w
    exact ⟨l, rfl⟩
  exact hsurj.countable

private lemma subgroup_stableTranslationLength {G X : Type*} [Group G] [PseudoMetricSpace X]
    [MulAction G X] (H : Subgroup G) (x₀ : X) (h : H) :
    MulAction.stableTranslationLength x₀ h = MulAction.stableTranslationLength x₀ (h : G) := by
  simp only [MulAction.stableTranslationLength_def]
  rfl

private lemma subgroup_isLoxodromic_iff {G X : Type*} [Group G] [PseudoMetricSpace X]
    [MulAction G X] (H : Subgroup G) (h : H) :
    MulAction.IsLoxodromic X h ↔ MulAction.IsLoxodromic X (h : G) := by
  simp only [MulAction.isLoxodromic_iff, subgroup_stableTranslationLength]

private lemma subgroup_boundaryFixSet {G X : Type*} [Group G] [PseudoMetricSpace X]
    [MulAction G X] [IsIsometricSMul G X] [Metric.IsGromovHyperbolic X]
    (H : Subgroup G) (o : X) (h : H) :
    MulAction.boundaryFixSet o h = MulAction.boundaryFixSet o (h : G) := by
  ext ξ
  induction ξ using Metric.GromovBoundary.ind with
  | h u hu =>
    rw [MulAction.mem_boundaryFixSet_iff, MulAction.mem_boundaryFixSet_iff,
      MulAction.smul_gromovBoundary_mk, MulAction.smul_gromovBoundary_mk]
    rfl

/-- No acylindrically hyperbolic group is virtually cyclic. -/
theorem IsAcylindricallyHyperbolic.not_isVirtuallyCyclic {G : Type u} [Group G]
    (hG : IsAcylindricallyHyperbolic G) : ¬ IsVirtuallyCyclic G := by
  obtain ⟨X, _, _, _, _, _, hacyl, o, hlim⟩ := (isAcylindricallyHyperbolic_iff G).mp hG
  obtain ⟨g, h, hg, hh, hdisj⟩ :=
    PaperLib.MulAction.IsAcylindrical.exists_independent_loxodromic
      (PaperLib.MulAction.isNonelementary_iff.mpr hlim)
  exact MulAction.not_isVirtuallyCyclic_of_exists_independent_loxodromic hg hh hdisj

/-- Every finite subset of an acylindrically hyperbolic group is contained in a countable
acylindrically hyperbolic subgroup. -/
theorem IsAcylindricallyHyperbolic.exists_countable_subgroup_containing {G : Type u} [Group G]
    (hG : IsAcylindricallyHyperbolic G) (F : Finset G) :
    ∃ H : Subgroup G, Countable H ∧ (F : Set G) ⊆ H ∧ IsAcylindricallyHyperbolic H := by
  obtain ⟨X, _, _, _, _, _, hacyl, o, hlim⟩ := (isAcylindricallyHyperbolic_iff G).mp hG
  obtain ⟨g, h, hg, hh, hdisj⟩ :=
    PaperLib.MulAction.IsAcylindrical.exists_independent_loxodromic
      (PaperLib.MulAction.isNonelementary_iff.mpr hlim)
  let s : Set G := (F : Set G) ∪ {g, h}
  let H : Subgroup G := Subgroup.closure s
  have hs_cnt : s.Countable :=
    F.countable_toSet.union ((Set.toFinite ({g, h} : Set G)).countable)
  have hH_cnt : Countable H := countable_subgroup_closure hs_cnt
  have hFH : (F : Set G) ⊆ H := Set.subset_union_left.trans Subgroup.subset_closure
  let g' : H := ⟨g, Subgroup.subset_closure (Or.inr (Set.mem_insert g {h}))⟩
  let h' : H := ⟨h, Subgroup.subset_closure (Or.inr (Set.mem_insert_of_mem g rfl))⟩
  have hg' : MulAction.IsLoxodromic X g' := (subgroup_isLoxodromic_iff H g').mpr hg
  have hh' : MulAction.IsLoxodromic X h' := (subgroup_isLoxodromic_iff H h').mpr hh
  have hdisj' : Disjoint (MulAction.boundaryFixSet o g') (MulAction.boundaryFixSet o h') := by
    rwa [subgroup_boundaryFixSet H o g', subgroup_boundaryFixSet H o h']
  have hH_ne : PaperLib.MulAction.IsNonelementary H o :=
    (MulAction.IsAcylindrical.isNonelementary_iff_exists_independent_loxodromic o).mpr
      ⟨g', h', hg', hh', hdisj'⟩
  refine ⟨H, hH_cnt, hFH, (isAcylindricallyHyperbolic_iff H).mpr ?_⟩
  exact ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Subgroup.instIsAcylindrical H, o, PaperLib.MulAction.isNonelementary_iff.mp hH_ne⟩

/-- Every acylindrically hyperbolic group contains a maximal finite normal subgroup containing all
finite normal subgroups. -/
theorem IsAcylindricallyHyperbolic.exists_maximal_finite_normal {G : Type u} [Group G]
    (hG : IsAcylindricallyHyperbolic G) :
    ∃ K : Subgroup G, K.Normal ∧ Finite K ∧
      ∀ N : Subgroup G, N.Normal → Finite N → N ≤ K := by
  obtain ⟨X, _, _, _, _, _, hacyl, o, hlim⟩ := (isAcylindricallyHyperbolic_iff G).mp hG
  have hne : PaperLib.MulAction.IsNonelementary G o :=
    PaperLib.MulAction.isNonelementary_iff.mpr hlim
  refine ⟨PaperLib.MulAction.limitSetPointwiseStabilizer G o,
    PaperLib.MulAction.normal_limitSetPointwiseStabilizer o,
    PaperLib.MulAction.IsAcylindrical.finite_limitSetPointwiseStabilizer hne, ?_⟩
  intro N hN hfin
  exact @PaperLib.MulAction.IsAcylindrical.le_limitSetPointwiseStabilizer_of_finite_normal
    G X _ _ _ _ _ _ hacyl o hne N hN hfin

/-- Every acylindrically hyperbolic group contains a unique maximal finite normal subgroup. -/
theorem IsAcylindricallyHyperbolic.existsUnique_maximal_finite_normal {G : Type u} [Group G]
    (hG : IsAcylindricallyHyperbolic G) :
    ∃! K : Subgroup G, K.Normal ∧ Finite K ∧
      ∀ N : Subgroup G, N.Normal → Finite N → N ≤ K := by
  obtain ⟨K, hK_norm, hK_fin, hK_max⟩ := hG.exists_maximal_finite_normal
  refine ⟨K, ⟨hK_norm, hK_fin, hK_max⟩, ?_⟩
  rintro K' ⟨hK'_norm, hK'_fin, hK'_max⟩
  exact le_antisymm (hK_max K' hK'_norm hK'_fin) (hK'_max K hK_norm hK_fin)

/-- No commutative group is acylindrically hyperbolic, since every pair of elements commutes and
hence cannot be independent loxodromic elements. -/
theorem not_isAcylindricallyHyperbolic_of_isMulCommutative {G : Type u} [Group G]
    [IsMulCommutative G] : ¬ IsAcylindricallyHyperbolic G := by
  intro hG
  obtain ⟨X, _, _, _, _, _, hacyl, o, hlim⟩ := (isAcylindricallyHyperbolic_iff G).mp hG
  obtain ⟨g, h, hg, hh, hdisj⟩ :=
    PaperLib.MulAction.IsAcylindrical.exists_independent_loxodromic
      (PaperLib.MulAction.isNonelementary_iff.mpr hlim)
  have hfix : h • hg.posFix o ∈ MulAction.boundaryFixSet o g := by
    have hm : h • hg.posFix o ∈ h • MulAction.boundaryFixSet o g :=
      Set.smul_mem_smul_set (hg.smul_posFix o)
    rw [← MulAction.boundaryFixSet_conj, mul_comm' h g, mul_inv_cancel_right] at hm
    exact hm
  rw [hg.boundaryFixSet_eq_pair o] at hfix
  rcases hfix with hfix | hfix
  · have hpair : hg.posFix o ∈ MulAction.boundaryFixSet o h := by
      rw [MulAction.mem_boundaryFixSet_iff, hfix]
    exact hdisj.le_bot ⟨hg.smul_posFix o, hpair⟩
  · have h2 : (h ^ 2) • hg.posFix o = hg.posFix o := by
      have hneg : h • hg.negFix o = hg.posFix o := by
        have hm : h • hg.negFix o ∈ h • MulAction.boundaryFixSet o g :=
          Set.smul_mem_smul_set (hg.smul_negFix o)
        rw [← MulAction.boundaryFixSet_conj, mul_comm' h g, mul_inv_cancel_right,
          hg.boundaryFixSet_eq_pair o] at hm
        rcases hm with h1 | h1
        · exact h1
        · exfalso
          exact hg.posFix_ne_negFix o (smul_left_cancel h (hfix.trans h1.symm))
      rw [sq, mul_smul, hfix, hneg]
    have hpow2 : hg.posFix o ∈ MulAction.boundaryFixSet o (h ^ (2 : ℤ)) := by
      rw [MulAction.mem_boundaryFixSet_iff, zpow_two, ← sq, h2]
    rw [MulAction.boundaryFixSet_zpow_of_ne_zero hh o (by norm_num)] at hpow2
    exact hdisj.le_bot ⟨hg.smul_posFix o, hpow2⟩

/-- An acylindrically hyperbolic group contains no central element of infinite order (since its
centralizer would have to fix the limit-set pair of any independent loxodromic element, forcing
contradiction via acylindricity / boundary dynamics). -/
theorem not_isAcylindricallyHyperbolic_of_mem_center_of_not_isOfFinOrder
    {G : Type u} [Group G] {z : G} (hz : z ∈ Subgroup.center G) (hinf : ¬ IsOfFinOrder z) :
    ¬ IsAcylindricallyHyperbolic G := by
  intro hG
  obtain ⟨X, _, _, _, _, _, hacyl, o, hlim⟩ := (isAcylindricallyHyperbolic_iff G).mp hG
  obtain ⟨g, h, hg, hh, hdisj⟩ :=
    PaperLib.MulAction.IsAcylindrical.exists_independent_loxodromic
      (PaperLib.MulAction.isNonelementary_iff.mpr hlim)
  have hfix : ∀ {a : G} (ha : MulAction.IsLoxodromic X a),
      z • ha.posFix o = ha.posFix o ∧ z • ha.negFix o = ha.negFix o ∨
      z • ha.posFix o = ha.negFix o ∧ z • ha.negFix o = ha.posFix o := fun {a} ha ↦ by
    have hz_pair : z • MulAction.boundaryFixSet o a = MulAction.boundaryFixSet o a := by
      rw [← MulAction.boundaryFixSet_conj, ← Subgroup.mem_center_iff.mp hz a,
        mul_inv_cancel_right]
    rw [ha.boundaryFixSet_eq_pair o] at hz_pair
    have hp : z • ha.posFix o = ha.posFix o ∨ z • ha.posFix o = ha.negFix o := by
      have hm : z • ha.posFix o ∈ ({ha.posFix o, ha.negFix o} : Set _) := by
        rw [← hz_pair]; exact Set.smul_mem_smul_set (by simp)
      simpa using hm
    have hn : z • ha.negFix o = ha.posFix o ∨ z • ha.negFix o = ha.negFix o := by
      have hm : z • ha.negFix o ∈ ({ha.posFix o, ha.negFix o} : Set _) := by
        rw [← hz_pair]; exact Set.smul_mem_smul_set (by simp)
      simpa using hm
    have hne_pn := ha.posFix_ne_negFix o
    rcases hp with hp | hp <;> rcases hn with hn | hn
    · exact False.elim (hne_pn (smul_left_cancel z (hp.trans hn.symm)))
    · exact Or.inl ⟨hp, hn⟩
    · exact Or.inr ⟨hp, hn⟩
    · exact False.elim (hne_pn (smul_left_cancel z (hp.trans hn.symm)))
  have hz2_g : (z ^ 2) • hg.posFix o = hg.posFix o ∧ (z ^ 2) • hg.negFix o = hg.negFix o := by
    rcases hfix hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by rw [sq, mul_smul, h1, h1], by rw [sq, mul_smul, h2, h2]⟩
    · exact ⟨by rw [sq, mul_smul, h1, h2], by rw [sq, mul_smul, h2, h1]⟩
  have hz2_h : (z ^ 2) • hh.posFix o = hh.posFix o ∧ (z ^ 2) • hh.negFix o = hh.negFix o := by
    rcases hfix hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by rw [sq, mul_smul, h1, h1], by rw [sq, mul_smul, h2, h2]⟩
    · exact ⟨by rw [sq, mul_smul, h1, h2], by rw [sq, mul_smul, h2, h1]⟩
  rcases MulAction.IsAcylindrical.isBounded_orbit_or_isLoxodromic (G := G) o (z ^ 2) with
      hbd | hz2_lox
  · obtain ⟨_, _, hord⟩ :=
      MulAction.IsAcylindrical.exists_orderOf_le_of_isBounded_orbit (G := G) (X := X)
    have hfin2 : IsOfFinOrder (z ^ 2) :=
      (hord o o (z ^ 2) hbd ⟨hg.posFix o, MulAction.mem_boundaryFixSet_iff.mpr hz2_g.1⟩).1
    obtain ⟨k, _, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin2
    exact hinf (isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * k, by omega, by simpa [pow_mul] using hpow⟩)
  · have hnd1 : ¬ Disjoint (MulAction.boundaryFixSet o (z ^ 2)) (MulAction.boundaryFixSet o g) :=
      Set.not_disjoint_iff.mpr ⟨hg.posFix o, MulAction.mem_boundaryFixSet_iff.mpr hz2_g.1,
        hg.smul_posFix o⟩
    have hnd2 : ¬ Disjoint (MulAction.boundaryFixSet o (z ^ 2)) (MulAction.boundaryFixSet o h) :=
      Set.not_disjoint_iff.mpr ⟨hh.posFix o, MulAction.mem_boundaryFixSet_iff.mpr hz2_h.1,
        hh.smul_posFix o⟩
    have heq1 := (MulAction.IsAcylindrical.boundaryFixSet_disjoint_or_eq o hz2_lox hg).resolve_left
      hnd1
    have heq2 := (MulAction.IsAcylindrical.boundaryFixSet_disjoint_or_eq o hz2_lox hh).resolve_left
      hnd2
    exact hdisj.le_bot ⟨hg.smul_posFix o, (heq1.symm.trans heq2) ▸ hg.smul_posFix o⟩

end AcylindricallyHyperbolicStructure

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

private lemma isReduced_replicate {α : Type*} (k : ℕ) (a : α × Bool) :
    FreeGroup.IsReduced (List.replicate k a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.replicate_succ, List.replicate_succ, FreeGroup.IsReduced, List.isChain_cons_cons]
      exact ⟨by simp, ih⟩

private lemma isReduced_replicate_append {α : Type*} {a b : α} (hab : a ≠ b) (k m : ℕ) :
    FreeGroup.IsReduced (List.replicate k (a, true) ++ List.replicate m (b, true)) := by
  refine List.isChain_append.mpr ⟨isReduced_replicate k _, isReduced_replicate m _, ?_⟩
  intro x hx y hy
  rw [List.getLast?_replicate] at hx; rw [List.head?_replicate] at hy
  split at hx <;> [simp at hx; split at hy <;>
    [simp at hy; (rw [Option.mem_def, Option.some.injEq] at hx hy; subst hx hy; simp [hab])]]

private lemma toWord_of_pow_mul_of_pow {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (k m : ℕ) :
    ((FreeGroup.of a) ^ k * (FreeGroup.of b) ^ m).toWord =
      List.replicate k (a, true) ++ List.replicate m (b, true) := by
  rw [FreeGroup.of, FreeGroup.of, FreeGroup.pow_mk, FreeGroup.pow_mk,
    List.flatten_replicate_singleton, List.flatten_replicate_singleton,
    FreeGroup.mul_mk, FreeGroup.toWord_mk]
  exact (isReduced_replicate_append hab k m).reduce_eq

private lemma commonPrefixLength_replicate_append {α : Type*} [DecidableEq α]
    (k : ℕ) (a : α) (l₁ l₂ : List α) :
    List.commonPrefixLength (List.replicate k a ++ l₁) (List.replicate k a ++ l₂) =
      k + List.commonPrefixLength l₁ l₂ := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]; omega

private lemma commonPrefixLength_replicate_self {α : Type*} [DecidableEq α]
    (m n : ℕ) (a : α) :
    List.commonPrefixLength (List.replicate m a) (List.replicate n a) = min m n := by
  induction m generalizing n with
  | zero => simp
  | succ m ih => cases n with | zero => simp | succ n => simp [List.replicate_succ, ih]

/-- Every finitely generated free group `FreeGroup (Fin n)` of rank `n ≥ 2` admits a hyperbolic
acylindrical Cayley graph with respect to the standard basis. -/
theorem hasHyperbolicAcylindricalCayley_freeGroup_fin {n : ℕ} (hn : 2 ≤ n) :
    HasHyperbolicAcylindricalCayley (FreeGroup (Fin n)) := by
  let P := FreeGroup.basisGenerators (Fin n)
  let S : Set (FreeGroup (Fin n)) := Set.range P.val
  have hS : Subgroup.closure S = ⊤ := P.closure_eq_top
  let _ : Fact (SimpleGraph.mulCayley S).Connected :=
    ⟨SimpleGraph.mulCayley_connected_iff.mpr hS⟩
  have hgp_eq : ∀ o' x' y' : (SimpleGraph.mulCayley S).WithGraphDist,
      Metric.gromovProduct o' x' y' =
        (List.commonPrefixLength (o'.toVert⁻¹ * x'.toVert).toWord
          (o'.toVert⁻¹ * y'.toVert).toWord : ℝ) := by
    intro o' x' y'
    set u := o'.toVert⁻¹ * x'.toVert; set v := o'.toVert⁻¹ * y'.toVert
    have huv : u⁻¹ * v = x'.toVert⁻¹ * y'.toVert := by dsimp only [u, v]; group
    have hnorm := FreeGroup.norm_inv_mul_add_two_mul_commonPrefixLength u v
    rw [huv] at hnorm
    have hd : ∀ a b : (SimpleGraph.mulCayley S).WithGraphDist,
        dist a b = ((a.toVert⁻¹ * b.toVert).norm : ℝ) := fun a b ↦ by
      rw [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def]
      have hdist : (SimpleGraph.mulCayley S).dist a.toVert b.toVert =
          (a.toVert⁻¹ * b.toVert).norm := by
        change P.mulCayley.dist a.toVert b.toVert = _
        rw [P.dist_mulCayley, FreeGroup.wordLength_basisGenerators]
      rw [hdist]
    rw [Metric.gromovProduct_eq, hd o' x', hd o' y', hd x' y']
    have hreal : ((u.norm : ℝ) + (v.norm : ℝ) - ((x'.toVert⁻¹ * y'.toVert).norm : ℝ)) =
        2 * (List.commonPrefixLength u.toWord v.toWord : ℝ) := by
      exact_mod_cast (by omega : (u.norm : ℤ) + (v.norm : ℤ) -
        ((x'.toVert⁻¹ * y'.toVert).norm : ℤ) =
        2 * (List.commonPrefixLength u.toWord v.toWord : ℤ))
    linarith
  have hhyp_graph : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).WithGraphDist := by
    refine ⟨0, le_rfl, fun w x y z ↦ ?_⟩
    rw [hgp_eq w x y, hgp_eq w y z, hgp_eq w x z, sub_zero]
    exact_mod_cast List.min_commonPrefixLength_le (w.toVert⁻¹ * x.toVert).toWord
      (w.toVert⁻¹ * y.toVert).toWord (w.toVert⁻¹ * z.toVert).toWord
  let _ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
    SimpleGraph.isGromovHyperbolic_withGraphDist_iff_toUnitMetricGraph.mp hhyp_graph
  let X := (SimpleGraph.mulCayley S).toUnitMetricGraph.Point
  let o : X := .vertex 1
  have hgp_vertex : ∀ x y : FreeGroup (Fin n),
      Metric.gromovProduct o (.vertex x) (.vertex y) =
        (List.commonPrefixLength x.toWord y.toWord : ℝ) := fun x y ↦ by
    have h1 := hgp_eq (.ofVert 1) (.ofVert x) (.ofVert y)
    simp only [inv_one, one_mul] at h1
    simpa only [o, ← SimpleGraph.toUnitMetricGraphVertex_ofVert,
      SimpleGraph.isometry_toUnitMetricGraphVertex.gromovProduct_eq] using h1
  let e₀ : Fin n := ⟨0, by omega⟩
  let e₁ : Fin n := ⟨1, by omega⟩
  have he01 : e₀ ≠ e₁ := by simp [e₀, e₁]
  let u : ℕ → ℕ → FreeGroup (Fin n) := fun k m ↦ (FreeGroup.of e₀) ^ k * (FreeGroup.of e₁) ^ m
  have hseq : ∀ k : ℕ, Metric.IsGromovSeq o (fun m ↦ u k m • o) := fun k M ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge M
    refine ⟨N, fun m hm p hp ↦ ?_⟩
    dsimp only [o, X]
    rw [SimpleGraph.smul_mulCayley_vertex, SimpleGraph.smul_mulCayley_vertex,
      mul_one, mul_one, hgp_vertex, toWord_of_pow_mul_of_pow he01,
      toWord_of_pow_mul_of_pow he01, commonPrefixLength_replicate_append,
      commonPrefixLength_replicate_self]
    exact hN.trans (by exact_mod_cast (by omega : N ≤ k + min m p))
  let ξ : ℕ → Metric.GromovBoundary o := fun k ↦
    Metric.GromovBoundary.mk (fun m ↦ u k m • o) (hseq k)
  have hinj : Function.Injective ξ := by
    intro k j hkj
    by_contra hne
    wlog hlt : k < j generalizing k j
    · exact this hkj.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    obtain ⟨N, hN⟩ :=
      (Metric.GromovBoundary.mk_eq_mk_iff (hseq k) (hseq (k + d + 1))).mp hkj ((k : ℝ) + 1)
    have hle := hN (N + 1) (by omega) N le_rfl
    dsimp only [o, X] at hle
    rw [SimpleGraph.smul_mulCayley_vertex, SimpleGraph.smul_mulCayley_vertex,
      mul_one, mul_one, hgp_vertex, toWord_of_pow_mul_of_pow he01,
      toWord_of_pow_mul_of_pow he01,
      show k + d + 1 = k + (d + 1) from Nat.add_assoc k d 1] at hle
    nth_rw 2 [List.replicate_add] at hle
    rw [List.append_assoc, commonPrefixLength_replicate_append] at hle
    have hzero : List.commonPrefixLength (List.replicate (N + 1) (e₁, true))
        (List.replicate (d + 1) (e₀, true) ++ List.replicate N (e₁, true)) = 0 := by
      simp [List.replicate_succ, he01.symm]
    rw [hzero, add_zero] at hle; linarith
  have hlim : (MulAction.limitSet (FreeGroup (Fin n)) o).Infinite :=
    (Set.infinite_range_of_injective hinj).mono (Set.range_subset_iff.mpr fun k ↦
      MulAction.mem_limitSet_iff_exists_seq.mpr ⟨u k, Metric.tendsto_inl_mk (hseq k)⟩)
  exact ⟨S, hS, inferInstance, P.isAcylindrical_mulCayley_of_finite, hlim⟩

/-- Every finitely generated free group `FreeGroup (Fin n)` of rank `n ≥ 2` is acylindrically
hyperbolic. -/
theorem isAcylindricallyHyperbolic_freeGroup_fin {n : ℕ} (hn : 2 ≤ n) :
    IsAcylindricallyHyperbolic (FreeGroup (Fin n)) :=
  (hasHyperbolicAcylindricalCayley_freeGroup_fin hn).isAcylindricallyHyperbolic

/-- The free group `FreeGroup (Fin 2)` is not virtually cyclic. -/
theorem not_isVirtuallyCyclic_freeGroup_fin_two :
    ¬ IsVirtuallyCyclic (FreeGroup (Fin 2)) :=
  isAcylindricallyHyperbolic_freeGroup_fin_two.not_isVirtuallyCyclic

/-- The infinite cyclic group `Multiplicative ℤ` is virtually cyclic and therefore not
acylindrically hyperbolic. -/
theorem not_isAcylindricallyHyperbolic_int :
    ¬ IsAcylindricallyHyperbolic (Multiplicative ℤ) :=
  fun h ↦ h.not_isVirtuallyCyclic inferInstance

/-- Positive witness of the third branch of Osin's trichotomy: `FreeGroup (Fin 2)` admits an
acylindrical isometric action on a Gromov hyperbolic geodesic space with infinitely many pairwise
independent loxodromic elements. -/
theorem exists_acylindrical_pairwise_independent_loxodromic_freeGroup_fin_two :
    ∃ (X : Type) (_ : PseudoMetricSpace X) (_ : TauCeti.IsGeodesicSpace X)
      (_ : MulAction (FreeGroup (Fin 2)) X) (_ : IsIsometricSMul (FreeGroup (Fin 2)) X)
      (_ : Metric.IsGromovHyperbolic X),
      MulAction.IsAcylindrical (FreeGroup (Fin 2)) X ∧
      ∃ (o : X) (f : ℕ → FreeGroup (Fin 2)),
        (∀ n, MulAction.IsLoxodromic X (f n)) ∧
        Pairwise fun i j ↦
          Disjoint (MulAction.boundaryFixSet o (f i)) (MulAction.boundaryFixSet o (f j)) := by
  obtain ⟨X, _, _, _, _, _, hacyl, o, hlim⟩ :=
    (isAcylindricallyHyperbolic_iff (FreeGroup (Fin 2))).mp
      isAcylindricallyHyperbolic_freeGroup_fin_two
  have hne : PaperLib.MulAction.IsNonelementary (FreeGroup (Fin 2)) o :=
    PaperLib.MulAction.isNonelementary_iff.mpr hlim
  obtain ⟨f, hf, hpw⟩ :=
    (MulAction.IsAcylindrical.isNonelementary_iff_exists_pairwise_independent_loxodromic o).mp hne
  exact ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hacyl, o, f, hf, hpw⟩

end Witnesses

end Group

namespace MulAction

section Witnesses

open scoped IntTranslationReal

/-- Witness of the virtually-cyclic loxodromic branch of Osin's trichotomy: `Multiplicative ℤ`
acting by translations on `ℝ` is acylindrical, virtually cyclic with a loxodromic element, has
unbounded orbits, and is not non-elementary. -/
theorem osin_trichotomy_witness_int_real :
    (Group.IsVirtuallyCyclic (Multiplicative ℤ) ∧
      ∃ g : Multiplicative ℤ, IsLoxodromic ℝ g) ∧
    ¬ Bornology.IsBounded (Set.range fun g : Multiplicative ℤ ↦ g • (0 : ℝ)) ∧
    ¬ PaperLib.MulAction.IsNonelementary (Multiplicative ℤ) (0 : ℝ) :=
  ⟨⟨inferInstance, Multiplicative.ofAdd 1, isLoxodromic_ofAdd_one_real⟩,
   not_isBounded_orbit_of_isLoxodromic (0 : ℝ) isLoxodromic_ofAdd_one_real,
   PaperLib.MulAction.not_isNonelementary_int_real⟩

end Witnesses

end MulAction
