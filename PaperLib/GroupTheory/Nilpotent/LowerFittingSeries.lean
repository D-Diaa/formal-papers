module

public import PaperLib.GroupTheory.Finite.Fitting
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.Perm.FinFour.Alternating
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# The Nilpotent Residual, the Lower Fitting Series, and Fitting Height

This module develops the nilpotent residual $\gamma_\infty(G)$, the lower Fitting series
$\gamma_\infty^{(k)}(G)$, `Group.HasFittingHeightLe`, `Group.fittingHeight`, Shumyatsky's theorem
characterizing `Group.HasFittingHeightLe G k` in finite groups by
`Subgroup.lowerFittingSeries G k = ⊥`, and concrete `[Nontrivial]` separation witnesses on
$\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$, $\mathrm{Sym}(3)$, $\mathrm{Sym}(4)$, and
$A_5$. All results are proved under standard Lean axioms.

## Main declarations

- `Subgroup.nilpotentResidual`, `Subgroup.isNilpotent_quotient_nilpotentResidual`,
  `Subgroup.nilpotentResidual_le_iff`, `Subgroup.nilpotentResidual_eq_bot_iff`,
  `Subgroup.nilpotentResidual_eq_iInf_lowerCentralSeries`,
  `Subgroup.lowerCentralSeries_nilpotentResidual_eq`, `Subgroup.map_nilpotentResidual_le`,
  `Subgroup.map_nilpotentResidual_of_surjective`, `MulEquiv.map_nilpotentResidual`.
- `Subgroup.lowerFittingSeries`, `Subgroup.lowerFittingSeries_antitone`,
  `Subgroup.lowerFittingSeries_add`, `Subgroup.lowerFittingSeries_mono_subgroup`,
  `Subgroup.map_lowerFittingSeries_le`, `Subgroup.map_lowerFittingSeries_of_surjective`,
  `MulEquiv.map_lowerFittingSeries`, `Subgroup.lowerFittingSeries_quotient_eq`.
- `Group.HasFittingHeightLe`, `Group.fittingHeight`, `Group.HasFittingHeightLe.mono`,
  `Group.HasFittingHeightLe.isSolvable`, `Group.hasFittingHeightLe_zero_iff`,
  `Group.hasFittingHeightLe_one_iff`, `Group.hasFittingHeightLe_two_iff`,
  `Group.HasFittingHeightLe.subgroup`, `Group.HasFittingHeightLe.quotient`,
  `Group.fittingHeight_le_iff`, `Subgroup.lowerFittingSeries_eq_bot_iff`,
  `Subgroup.lowerFittingSeries_eq_bot_iff_hasFittingHeightLe`, and separation witnesses on
  $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$, $\mathrm{Sym}(3)$, $\mathrm{Sym}(4)$, $A_5$.
-/

public section

open scoped commutatorElement

/-! ### 1. The nilpotent residual -/

namespace Subgroup

/-- The *nilpotent residual* of $G$: intersection of normal subgroups with nilpotent quotient. -/
def nilpotentResidual (G : Type*) [Group G] : Subgroup G :=
  sInf {N : Subgroup G | ∃ (_ : N.Normal), Group.IsNilpotent (G ⧸ N)}

/-- Definitional expansion of `Subgroup.nilpotentResidual`. -/
theorem nilpotentResidual_def (G : Type*) [Group G] : nilpotentResidual G =
    sInf {N : Subgroup G | ∃ (_ : N.Normal), Group.IsNilpotent (G ⧸ N)} := by rfl

/-- Any normal subgroup with nilpotent quotient contains `Subgroup.nilpotentResidual G`. -/
theorem nilpotentResidual_le_of_isNilpotent_quotient {G : Type*} [Group G] {N : Subgroup G}
    [hN : N.Normal] (hQ : Group.IsNilpotent (G ⧸ N)) : nilpotentResidual G ≤ N := sInf_le ⟨hN, hQ⟩

/-- In a nilpotent group, the nilpotent residual is trivial ($\bot$). -/
theorem nilpotentResidual_eq_bot_of_isNilpotent (G : Type*) [Group G] [Group.IsNilpotent G] :
    nilpotentResidual G = ⊥ :=
  le_bot_iff.mp <| nilpotentResidual_le_of_isNilpotent_quotient
    ((Group.isNilpotent_congr (QuotientGroup.quotientBot (G := G))).mpr inferInstance)

/-- In a subsingleton group, the nilpotent residual is $\bot$. -/
@[simp, grind =]
theorem nilpotentResidual_bot_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    nilpotentResidual G = ⊥ := Subsingleton.elim _ _

/-- Group homomorphisms map the nilpotent residual into the codomain's nilpotent residual. -/
theorem map_nilpotentResidual_le {G H : Type*} [Group G] [Group H] (f : G →* H) :
    (nilpotentResidual G).map f ≤ nilpotentResidual H := by
  rw [nilpotentResidual_def H, le_sInf_iff]; rintro N ⟨hN, hQ⟩; rw [map_le_iff_le_comap]
  have hnorm : (N.comap f).Normal := hN.comap f
  let φ : G →* H ⧸ N := (QuotientGroup.mk' N).comp f
  have hker : φ.ker = N.comap f := by rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  exact nilpotentResidual_le_of_isNilpotent_quotient ((Group.isNilpotent_congr
    ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivRange φ)).symm).mp inferInstance)

end Subgroup

/-- Group isomorphisms preserve the nilpotent residual. -/
@[simp, grind =]
theorem MulEquiv.map_nilpotentResidual {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    (Subgroup.nilpotentResidual G).map (e : G →* G') = Subgroup.nilpotentResidual G' := by
  refine le_antisymm (Subgroup.map_nilpotentResidual_le (e : G →* G')) ?_
  calc Subgroup.nilpotentResidual G'
      = ((Subgroup.nilpotentResidual G').map (e.symm : G' →* G)).map (e : G →* G') := by
          simp [Subgroup.map_map]
    _ ≤ (Subgroup.nilpotentResidual G).map (e : G →* G') :=
          Subgroup.map_mono (Subgroup.map_nilpotentResidual_le (e.symm : G' →* G))

namespace Subgroup

section NilpotentResidual

variable {G H : Type*} [Group G] [Group H]

/-- The nilpotent residual is characteristic in $G$. -/
instance instCharacteristicNilpotentResidual : (nilpotentResidual G).Characteristic :=
  characteristic_iff_map_eq.mpr fun ϕ ↦ ϕ.map_nilpotentResidual

/-- The nilpotent residual is normal in $G$. -/
instance instNormalNilpotentResidual : (nilpotentResidual G).Normal := normal_of_characteristic _

/-- The nilpotent residual is contained in the commutator subgroup $[G, G]$. -/
theorem nilpotentResidual_le_commutator : nilpotentResidual G ≤ _root_.commutator G := by
  have : IsMulCommutative (G ⧸ _root_.commutator G) :=
    (Normal.quotient_commutative_iff_commutator_le).mpr le_rfl
  exact nilpotentResidual_le_of_isNilpotent_quotient inferInstance

/-- The nilpotent residual of a subgroup maps into the ambient nilpotent residual. -/
theorem map_nilpotentResidual_le_of_le (H : Subgroup G) :
    (nilpotentResidual H).map H.subtype ≤ nilpotentResidual G := map_nilpotentResidual_le _

/-- Every term of the lower central series contains the nilpotent residual. -/
theorem nilpotentResidual_le_lowerCentralSeries (n : ℕ) :
    nilpotentResidual G ≤ (⊤ : Subgroup G).lowerCentralSeries n := by
  let L := (⊤ : Subgroup G).lowerCentralSeries n
  have hnorm : L.Normal := lowerCentralSeries_normal ⊤ n
  have hbot : (⊤ : Subgroup (G ⧸ L)).lowerCentralSeries n = ⊥ := by
    rw [← map_top_of_surjective (QuotientGroup.mk' L) (QuotientGroup.mk'_surjective L),
      ← map_lowerCentralSeries, map_eq_bot_iff, QuotientGroup.ker_mk']
  exact nilpotentResidual_le_of_isNilpotent_quotient
    (nilpotent_iff_lowerCentralSeries.mpr ⟨n, hbot⟩)

private lemma lowerCentralSeries_eq_of_eq_succ {K : Subgroup G} {i : ℕ}
    (hi : K.lowerCentralSeries i = K.lowerCentralSeries (i + 1)) :
    ∀ j, i ≤ j → K.lowerCentralSeries j = K.lowerCentralSeries i := fun j hij ↦ by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ _ _ ih => rw [lowerCentralSeries_succ, ih, ← lowerCentralSeries_succ, hi]

section NilpotentResidualFinite

variable [Finite G]

private lemma exists_lt_card_lowerCentralSeries_eq_succ :
    ∃ i < Nat.card G,
      (⊤ : Subgroup G).lowerCentralSeries i = (⊤ : Subgroup G).lowerCentralSeries (i + 1) := by
  by_contra h; push Not at h
  have hdec : ∀ i ≤ Nat.card G,
      Nat.card ((⊤ : Subgroup G).lowerCentralSeries i) + i ≤ Nat.card G := fun i hi ↦ by
    induction i with
    | zero => simp [lowerCentralSeries_zero]
    | succ i ih =>
      have := ih (Nat.le_of_succ_le hi)
      have hlt : Nat.card ((⊤ : Subgroup G).lowerCentralSeries (i + 1)) <
          Nat.card ((⊤ : Subgroup G).lowerCentralSeries i) :=
        lt_of_not_ge fun hge ↦ h i hi (eq_of_le_of_card_ge
          ((⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ i)) hge).symm
      omega
  have := hdec (Nat.card G) le_rfl
  have : 0 < Nat.card ((⊤ : Subgroup G).lowerCentralSeries (Nat.card G)) := Nat.card_pos; omega

/-- In a finite group $G$, the quotient $G / \gamma_\infty(G)$ is nilpotent. -/
theorem isNilpotent_quotient_nilpotentResidual : Group.IsNilpotent (G ⧸ nilpotentResidual G) := by
  let S : Set (Subgroup G) := {N : Subgroup G | ∃ (_ : N.Normal), Group.IsNilpotent (G ⧸ N)}
  let Q : S → Type _ := fun N ↦ @HasQuotient.Quotient G (Subgroup G) _ N.1
  let _instG : ∀ N : S, Group (Q N) := fun N ↦ @QuotientGroup.Quotient.group G _ N.1 N.2.choose
  let _instN : ∀ N : S, Group.IsNilpotent (Q N) := fun N ↦ N.2.choose_spec
  let δ : G →* ∀ N : S, Q N := MonoidHom.pi fun N ↦ @QuotientGroup.mk' G _ N.1 N.2.choose
  have hker : δ.ker = nilpotentResidual G := by
    ext g; rw [MonoidHom.mem_ker, nilpotentResidual_def, mem_sInf]
    exact ⟨fun hg N hN ↦ (@QuotientGroup.eq_one_iff G _ N hN.choose g).mp (congrFun hg ⟨N, hN⟩),
      fun hg ↦ funext fun ⟨N, hN⟩ ↦ (@QuotientGroup.eq_one_iff G _ N hN.choose g).mpr (hg N hN)⟩
  have _ : Finite S := Subtype.finite; have _ : Group.IsNilpotent (∀ N : S, Q N) := inferInstance
  exact (Group.isNilpotent_congr (QuotientGroup.quotientMulEquivOfEq hker)).mp
    ((Group.isNilpotent_congr (QuotientGroup.quotientKerEquivRange δ).symm).mp inferInstance)

/-- In a finite group, $\gamma_\infty(G) \le N$ iff $G / N$ is nilpotent. -/
@[simp, grind =]
theorem nilpotentResidual_le_iff {N : Subgroup G} [N.Normal] :
    nilpotentResidual G ≤ N ↔ Group.IsNilpotent (G ⧸ N) := by
  refine ⟨fun hle ↦ ?_, nilpotentResidual_le_of_isNilpotent_quotient⟩
  have := isNilpotent_quotient_nilpotentResidual (G := G)
  exact Group.nilpotent_of_surjective
    (QuotientGroup.map (nilpotentResidual G) N (MonoidHom.id G) hle) fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
      exact ⟨QuotientGroup.mk' (nilpotentResidual G) g, rfl⟩

/-- A finite group has trivial nilpotent residual iff it is nilpotent. -/
@[simp, grind =]
theorem nilpotentResidual_eq_bot_iff : nilpotentResidual G = ⊥ ↔ Group.IsNilpotent G := by
  rw [← le_bot_iff, nilpotentResidual_le_iff]
  exact Group.isNilpotent_congr (QuotientGroup.quotientBot (G := G))

/-- In a finite group, some finite lower central term equals the nilpotent residual. -/
theorem exists_lowerCentralSeries_eq_nilpotentResidual :
    ∃ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n = nilpotentResidual G := by
  obtain ⟨n, hn⟩ :=
    nilpotent_iff_lowerCentralSeries.mp (isNilpotent_quotient_nilpotentResidual (G := G))
  refine ⟨n, le_antisymm ?_ (nilpotentResidual_le_lowerCentralSeries n)⟩
  rw [← map_top_of_surjective (QuotientGroup.mk' (nilpotentResidual G))
      (QuotientGroup.mk'_surjective _), ← map_lowerCentralSeries] at hn
  rwa [map_eq_bot_iff, QuotientGroup.ker_mk'] at hn

/-- In a finite group, $\gamma_\infty(G) = \bigcap_{n} \gamma_n(G)$. -/
theorem nilpotentResidual_eq_iInf_lowerCentralSeries :
    nilpotentResidual G = ⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n := by
  refine le_antisymm (le_iInf nilpotentResidual_le_lowerCentralSeries) ?_
  obtain ⟨n, hn⟩ := exists_lowerCentralSeries_eq_nilpotentResidual (G := G)
  exact (iInf_le (fun m ↦ (⊤ : Subgroup G).lowerCentralSeries m) n).trans hn.le

/-- In a finite group $G$, $\gamma_{|G|}(G) = \gamma_\infty(G)$. -/
theorem lowerCentralSeries_nilpotentResidual_eq :
    (⊤ : Subgroup G).lowerCentralSeries (Nat.card G) = nilpotentResidual G := by
  obtain ⟨m, hm⟩ := exists_lowerCentralSeries_eq_nilpotentResidual (G := G)
  obtain ⟨i, hi, heq⟩ := exists_lt_card_lowerCentralSeries_eq_succ (G := G)
  have hcard := lowerCentralSeries_eq_of_eq_succ heq (Nat.card G) hi.le
  rcases le_total m i with hmi | him
  · exact hcard.trans (le_antisymm
      (((⊤ : Subgroup G).lowerCentralSeries_antitone hmi).trans hm.le)
      (nilpotentResidual_le_lowerCentralSeries i))
  · exact hcard.trans ((lowerCentralSeries_eq_of_eq_succ heq m him).symm.trans hm)

/-- Surjective homomorphisms from finite groups preserve the nilpotent residual. -/
theorem map_nilpotentResidual_of_surjective {f : G →* H} (hf : Function.Surjective f) :
    (nilpotentResidual G).map f = nilpotentResidual H := by
  refine le_antisymm (map_nilpotentResidual_le f) ?_
  let K := (nilpotentResidual G).map f
  have hK : K.Normal := (instNormalNilpotentResidual).map f hf
  have := isNilpotent_quotient_nilpotentResidual (G := G)
  refine nilpotentResidual_le_of_isNilpotent_quotient (Group.nilpotent_of_surjective
    (QuotientGroup.map (nilpotentResidual G) K f (map_le_iff_le_comap.mp le_rfl)) ?_)
  intro q; obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective K q; obtain ⟨x, rfl⟩ := hf y
  exact ⟨QuotientGroup.mk' (nilpotentResidual G) x, rfl⟩

/-- In a finite group, the nilpotent residual of $G / N$ is the image of $\gamma_\infty(G)$. -/
theorem nilpotentResidual_quotient_eq (N : Subgroup G) [N.Normal] :
    (nilpotentResidual G).map (QuotientGroup.mk' N) = nilpotentResidual (G ⧸ N) :=
  map_nilpotentResidual_of_surjective (QuotientGroup.mk'_surjective N)

end NilpotentResidualFinite

end NilpotentResidual

/-! ### 2. The lower Fitting series -/

/-- The *lower Fitting series* $(\gamma_\infty^{(i)}(G))_{i \in \mathbb{N}}$ of $G$. -/
def lowerFittingSeries (G : Type*) [Group G] : ℕ → Subgroup G
  | 0 => ⊤
  | i + 1 => (nilpotentResidual ↥(lowerFittingSeries G i)).map (lowerFittingSeries G i).subtype

/-- Zeroth term of the lower Fitting series: `lowerFittingSeries G 0 = ⊤`. -/
@[simp, grind =]
theorem lowerFittingSeries_zero (G : Type*) [Group G] : lowerFittingSeries G 0 = ⊤ := by rfl

/-- Recursive step of `Subgroup.lowerFittingSeries`. -/
theorem lowerFittingSeries_succ (G : Type*) [Group G] (i : ℕ) : lowerFittingSeries G (i + 1) =
    (nilpotentResidual ↥(lowerFittingSeries G i)).map (lowerFittingSeries G i).subtype := by rfl

end Subgroup

/-- Group isomorphisms preserve every term of the lower Fitting series. -/
@[simp, grind =]
theorem MulEquiv.map_lowerFittingSeries {G G' : Type*} [Group G] [Group G'] (e : G ≃* G')
    (i : ℕ) :
    (Subgroup.lowerFittingSeries G i).map (e : G →* G') = Subgroup.lowerFittingSeries G' i := by
  induction i with
  | zero => rw [Subgroup.lowerFittingSeries_zero, Subgroup.lowerFittingSeries_zero,
      Subgroup.map_top, MonoidHom.range_eq_top.mpr e.surjective]
  | succ i ih =>
    let L := Subgroup.lowerFittingSeries G i; let L' := Subgroup.lowerFittingSeries G' i
    let eL : ↥L ≃* ↥L' :=
      (L.equivMapOfInjective (e : G →* G') e.injective).trans (MulEquiv.subgroupCongr ih)
    have hcomp : L'.subtype.comp (eL : ↥L →* ↥L') = (e : G →* G').comp L.subtype := by ext; rfl
    rw [Subgroup.lowerFittingSeries_succ, Subgroup.lowerFittingSeries_succ,
      Subgroup.map_map, ← hcomp, ← Subgroup.map_map, eL.map_nilpotentResidual]

namespace Subgroup

/-- First term of the lower Fitting series: `lowerFittingSeries G 1 = nilpotentResidual G`. -/
@[simp, grind =]
theorem lowerFittingSeries_one (G : Type*) [Group G] :
    lowerFittingSeries G 1 = nilpotentResidual G := by
  rw [lowerFittingSeries_succ, lowerFittingSeries_zero]
  exact (topEquiv (G := G)).map_nilpotentResidual

/-- In a subsingleton group, every term of the lower Fitting series is $\bot$. -/
@[simp, grind =]
theorem lowerFittingSeries_bot_of_subsingleton (G : Type*) [Group G] [Subsingleton G] (i : ℕ) :
    lowerFittingSeries G i = ⊥ := Subsingleton.elim _ _

/-- The lower Fitting series is antitone. -/
theorem lowerFittingSeries_antitone (G : Type*) [Group G] : Antitone (lowerFittingSeries G) :=
  antitone_nat_of_succ_le fun _ ↦ map_subtype_le _

/-- Composition law: `lowerFittingSeries G (a + b) = (lowerFittingSeries L_a b).map subtype`. -/
theorem lowerFittingSeries_add (G : Type*) [Group G] (a b : ℕ) :
    lowerFittingSeries G (a + b) =
      (lowerFittingSeries ↥(lowerFittingSeries G a) b).map (lowerFittingSeries G a).subtype := by
  induction b with
  | zero => rw [add_zero, lowerFittingSeries_zero, map_top, range_subtype]
  | succ b ih =>
    let La := lowerFittingSeries G a; let Lb := lowerFittingSeries ↥La b
    let Lab := lowerFittingSeries G (a + b)
    let e : ↥Lb ≃* ↥Lab := (Lb.equivMapOfInjective La.subtype La.subtype_injective).trans
      (MulEquiv.subgroupCongr ih.symm)
    have hcomp : Lab.subtype.comp (e : ↥Lb →* ↥Lab) = La.subtype.comp Lb.subtype := by ext; rfl
    rw [← Nat.add_assoc, lowerFittingSeries_succ, lowerFittingSeries_succ,
      map_map, ← hcomp, ← map_map, e.map_nilpotentResidual]

variable {G H : Type*} [Group G] [Group H]

/-- Every term of the lower Fitting series is characteristic in $G$. -/
instance instCharacteristicLowerFittingSeries (i : ℕ) : (lowerFittingSeries G i).Characteristic :=
  characteristic_iff_map_eq.mpr fun ϕ ↦ ϕ.map_lowerFittingSeries i

/-- Every term of the lower Fitting series is normal in $G$. -/
instance instNormalLowerFittingSeries (i : ℕ) : (lowerFittingSeries G i).Normal :=
  normal_of_characteristic _

/-- Homomorphisms map each lower Fitting term into the corresponding codomain term. -/
theorem map_lowerFittingSeries_le (f : G →* H) (k : ℕ) :
    (lowerFittingSeries G k).map f ≤ lowerFittingSeries H k := by
  induction k with
  | zero => rw [lowerFittingSeries_zero, lowerFittingSeries_zero]; exact le_top
  | succ k ih =>
    let LG := lowerFittingSeries G k; let LH := lowerFittingSeries H k
    let fk : ↥LG →* ↥LH := (f.comp LG.subtype).codRestrict LH fun x ↦ ih (mem_map_of_mem f x.2)
    have hcomp : LH.subtype.comp fk = f.comp LG.subtype := by ext; rfl
    rw [lowerFittingSeries_succ, lowerFittingSeries_succ, map_map, ← hcomp, ← map_map]
    exact map_mono (map_nilpotentResidual_le fk)

/-- Subgroup monotonicity of the lower Fitting series. -/
theorem lowerFittingSeries_mono_subgroup (H : Subgroup G) (k : ℕ) :
    (lowerFittingSeries H k).map H.subtype ≤ lowerFittingSeries G k :=
  map_lowerFittingSeries_le H.subtype k

/-- Surjective homomorphisms from finite groups preserve the lower Fitting series. -/
theorem map_lowerFittingSeries_of_surjective [Finite G] {f : G →* H}
    (hf : Function.Surjective f) (k : ℕ) :
    (lowerFittingSeries G k).map f = lowerFittingSeries H k := by
  induction k with
  | zero => rw [lowerFittingSeries_zero, lowerFittingSeries_zero, map_top,
      MonoidHom.range_eq_top.mpr hf]
  | succ k ih =>
    let LG := lowerFittingSeries G k; let LH := lowerFittingSeries H k
    let fk : ↥LG →* ↥LH := (f.comp LG.subtype).codRestrict LH fun x ↦ by
      change f x.1 ∈ lowerFittingSeries H k; rw [← ih]; exact mem_map_of_mem f x.2
    have hfk : Function.Surjective fk := fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, hx, hxy⟩ := mem_map.mp (show y ∈ LG.map f by rwa [ih])
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    have hcomp : LH.subtype.comp fk = f.comp LG.subtype := by ext; rfl
    rw [lowerFittingSeries_succ, lowerFittingSeries_succ, map_map, ← hcomp, ← map_map,
      map_nilpotentResidual_of_surjective hfk]

/-- In a finite group, the lower Fitting series of $G / N$ is the image of that of $G$. -/
theorem lowerFittingSeries_quotient_eq [Finite G] (N : Subgroup G) [N.Normal] (k : ℕ) :
    (lowerFittingSeries G k).map (QuotientGroup.mk' N) = lowerFittingSeries (G ⧸ N) k :=
  map_lowerFittingSeries_of_surjective (QuotientGroup.mk'_surjective N) k

end Subgroup

/-! ### 3. Fitting height -/

namespace Group

/-- A group $G$ has *Fitting height at most $k$* if it has a normal series of length $k$ with
nilpotent factors. -/
def HasFittingHeightLe (G : Type*) [Group G] (k : ℕ) : Prop :=
  ∃ (s : Fin (k + 1) → Subgroup G) (hs : ∀ i, (s i).Normal),
    s 0 = ⊥ ∧ s (Fin.last k) = ⊤ ∧ Monotone s ∧
      ∀ i : Fin k, have := hs i.castSucc
        IsNilpotent (↥(s i.succ) ⧸ (s i.castSucc).subgroupOf (s i.succ))

/-- Definitional expansion of `Group.HasFittingHeightLe`. -/
theorem hasFittingHeightLe_def (G : Type*) [Group G] (k : ℕ) : HasFittingHeightLe G k =
    ∃ (s : Fin (k + 1) → Subgroup G) (hs : ∀ i, (s i).Normal), s 0 = ⊥ ∧ s (Fin.last k) = ⊤ ∧
      Monotone s ∧ ∀ i : Fin k, have := hs i.castSucc
        IsNilpotent (↥(s i.succ) ⧸ (s i.castSucc).subgroupOf (s i.succ)) := by rfl

/-- Characterization of `Group.HasFittingHeightLe` in terms of a nilpotent-factor series. -/
theorem hasFittingHeightLe_iff {G : Type*} [Group G] {k : ℕ} : HasFittingHeightLe G k ↔
    ∃ (s : Fin (k + 1) → Subgroup G) (hs : ∀ i, (s i).Normal), s 0 = ⊥ ∧ s (Fin.last k) = ⊤ ∧
      Monotone s ∧ ∀ i : Fin k, have := hs i.castSucc
        IsNilpotent (↥(s i.succ) ⧸ (s i.castSucc).subgroupOf (s i.succ)) := by rfl

/-- The *Fitting height* of $G$, defined as the least $k$ with `HasFittingHeightLe G k`. -/
noncomputable def fittingHeight (G : Type*) [Group G] : ℕ := sInf {k : ℕ | HasFittingHeightLe G k}

/-- Definitional expansion of `Group.fittingHeight`. -/
theorem fittingHeight_def (G : Type*) [Group G] :
    fittingHeight G = sInf {k : ℕ | HasFittingHeightLe G k} := by rfl

end Group

private lemma hasFittingHeightLe_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {k : ℕ} (hG : Group.HasFittingHeightLe G k) : Group.HasFittingHeightLe H k := by
  obtain ⟨s, hs, h0, hlast, hmono, hnil⟩ := hG
  let t : Fin (k + 1) → Subgroup H := fun i ↦ (s i).map (e : G →* H)
  have ht : ∀ i, (t i).Normal := fun i ↦ (hs i).map (e : G →* H) e.surjective
  refine ⟨t, ht, by simp [t, h0], ?_, fun _ _ hij ↦ Subgroup.map_mono (hmono hij), fun i ↦ ?_⟩
  · rw [show t (Fin.last k) = (s (Fin.last k)).map (e : G →* H) from rfl, hlast,
      Subgroup.map_top, MonoidHom.range_eq_top.mpr e.surjective]
  · have := hs i.castSucc; have := ht i.castSucc
    let ei : ↥(s i.succ) ≃* ↥(t i.succ) := (s i.succ).equivMapOfInjective (e : G →* H) e.injective
    have himap : ((s i.castSucc).subgroupOf (s i.succ)).map (ei : ↥(s i.succ) →* ↥(t i.succ)) =
        (t i.castSucc).subgroupOf (t i.succ) := by
      ext ⟨y, hy⟩; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
      refine ⟨fun ⟨⟨x, hx⟩, hxm, hxy⟩ ↦ ?_, fun hym ↦ ?_⟩
      · have hxy' : (e : G →* H) x = y := congrArg Subtype.val hxy
        exact hxy' ▸ Subgroup.mem_map_of_mem _ hxm
      · obtain ⟨x, hxm, hxy⟩ := Subgroup.mem_map.mp hym
        obtain ⟨x', hx', hxy'⟩ := Subgroup.mem_map.mp hy
        exact ⟨⟨x, e.injective (hxy'.trans hxy.symm) ▸ hx'⟩, hxm, Subtype.ext hxy⟩
    have := hnil i
    exact (Group.isNilpotent_congr (QuotientGroup.congr _ _ ei himap)).mp inferInstance

/-- Isomorphic groups satisfy `Group.HasFittingHeightLe` for the same bounds `k`. -/
theorem MulEquiv.hasFittingHeightLe_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (k : ℕ) : Group.HasFittingHeightLe G k ↔ Group.HasFittingHeightLe H k :=
  ⟨hasFittingHeightLe_of_mulEquiv e, hasFittingHeightLe_of_mulEquiv e.symm⟩

/-- Isomorphic groups have the same Fitting height. -/
theorem MulEquiv.fittingHeight_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.fittingHeight G = Group.fittingHeight H := by
  simp only [Group.fittingHeight_def]; congr 1; ext k; exact e.hasFittingHeightLe_congr k

namespace Group

variable {G : Type*} [Group G]

private noncomputable def topQuotientEquiv (N : Subgroup G) [N.Normal] :
    (↥(⊤ : Subgroup G) ⧸ N.subgroupOf ⊤) ≃* G ⧸ N := by
  let φ : ↥(⊤ : Subgroup G) →* G ⧸ N := (QuotientGroup.mk' N).comp Subgroup.topEquiv.toMonoidHom
  exact (QuotientGroup.quotientMulEquivOfEq (by
    ext x; rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    exact (QuotientGroup.eq_one_iff x.1).symm)).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ
      ((QuotientGroup.mk'_surjective N).comp Subgroup.topEquiv.surjective))

private def botSubgroupOfEquiv (N : Subgroup G) : (↥N ⧸ (⊥ : Subgroup G).subgroupOf N) ≃* N :=
  (QuotientGroup.quotientMulEquivOfEq (by ext; simp)).trans (QuotientGroup.quotientBot (G := ↥N))

/-- Monotonicity of `Group.HasFittingHeightLe` in the height bound `k`. -/
theorem HasFittingHeightLe.mono {k m : ℕ} (hk : HasFittingHeightLe G k) (hkm : k ≤ m) :
    HasFittingHeightLe G m := by
  obtain ⟨s, hs, h0, hlast, hmono, hnil⟩ := hk
  let clamp : Fin (m + 1) → Fin (k + 1) :=
    fun j ↦ ⟨min j.1 k, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  let t : Fin (m + 1) → Subgroup G := fun j ↦ s (clamp j)
  have ht : ∀ j, (t j).Normal := fun j ↦ hs (clamp j)
  refine ⟨t, ht, by simp [t, clamp, h0],
    by simpa only [t, show clamp (Fin.last m) = Fin.last k from
      Fin.ext (Nat.min_eq_right hkm)] using hlast,
    fun j₁ j₂ hj ↦ hmono (by change min j₁.1 k ≤ min j₂.1 k; omega), fun j ↦ ?_⟩
  have := ht j.castSucc
  by_cases hjk : j.1 < k
  · let j' : Fin k := ⟨j.1, hjk⟩; have := hs j'.castSucc; have := hnil j'
    exact (isNilpotent_congr (QuotientGroup.equivQuotientSubgroupOfOfEq
      (congrArg s (Fin.ext (Nat.min_eq_left hjk.le) : clamp j.castSucc = j'.castSucc))
      (congrArg s (Fin.ext (Nat.min_eq_left (Nat.succ_le_of_lt hjk)) :
        clamp j.succ = j'.succ)))).mpr inferInstance
  · have hts : t j.castSucc = t j.succ := by
      simp [t, clamp, Nat.min_eq_right (Nat.le_of_not_lt hjk),
        Nat.min_eq_right (Nat.le_succ_of_le (Nat.le_of_not_lt hjk))]
    have : Subsingleton (↥(t j.succ) ⧸ (t j.castSucc).subgroupOf (t j.succ)) :=
      QuotientGroup.subsingleton_iff.mpr (by rw [hts, Subgroup.subgroupOf_self])
    infer_instance

/-- Every group of finite Fitting height is solvable. -/
theorem HasFittingHeightLe.isSolvable {k : ℕ} (hk : HasFittingHeightLe G k) : IsSolvable G := by
  obtain ⟨s, hs, h0, hlast, hmono, hnil⟩ := hk
  have hsolv : ∀ j : ℕ, (hj : j ≤ k) → IsSolvable ↥(s ⟨j, Nat.lt_succ_of_le hj⟩) := by
    intro j hj; induction j with
    | zero =>
      have : Subsingleton ↥(s ⟨0, Nat.lt_succ_of_le hj⟩) := h0 ▸ inferInstance; infer_instance
    | succ j ih =>
      let j' : Fin k := ⟨j, hj⟩; let M := s j'.castSucc; let N := s j'.succ
      have _ := hs j'.castSucc; have _ := Subgroup.normal_subgroupOf (H := M) (N := N)
      have _hMs : IsSolvable ↥M := ih (Nat.le_of_succ_le hj)
      have hsub : IsSolvable ↥(M.subgroupOf N) := isSolvable_of_isSolvable_injective
        (f := (Subgroup.subgroupOfEquivOfLe (hmono j'.castSucc_le_succ)).toMonoidHom)
        (Subgroup.subgroupOfEquivOfLe _).injective
      exact (isSolvable_iff_subgroup_quotient (M.subgroupOf N)).mpr
        ⟨hsub, @Group.IsNilpotent.to_isSolvable _ _ (hnil j')⟩
  have htop : IsSolvable ↥(s (Fin.last k)) := hsolv k le_rfl; rw [hlast] at htop
  exact isSolvable_of_surjective (f := (⊤ : Subgroup G).subtype) fun g ↦ ⟨⟨g, by simp⟩, rfl⟩

/-- A group has Fitting height `0` iff it is trivial (`Subsingleton G`). -/
@[simp, grind =]
theorem hasFittingHeightLe_zero_iff : HasFittingHeightLe G 0 ↔ Subsingleton G := by
  refine ⟨fun ⟨s, _, h0, hlast, _, _⟩ ↦ ?_, fun _ ↦ ⟨fun _ ↦ ⊥, fun _ ↦ inferInstance,
    rfl, Subsingleton.elim _ _, fun _ _ _ ↦ le_rfl, fun i ↦ Fin.elim0 i⟩⟩
  have hbot : (⊤ : Subgroup G) = ⊥ := hlast.symm.trans h0
  exact ⟨fun a b ↦ (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top a)).trans
    (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top b)).symm⟩

/-- A group has Fitting height at most `1` iff it is nilpotent. -/
@[simp, grind =]
theorem hasFittingHeightLe_one_iff : HasFittingHeightLe G 1 ↔ IsNilpotent G := by
  refine ⟨fun ⟨s, hs, h0, hlast, _, hnil⟩ ↦ ?_, fun hnil ↦ ?_⟩
  · have := hs 0
    exact (isNilpotent_congr ((QuotientGroup.equivQuotientSubgroupOfOfEq
      (show s (0 : Fin 1).castSucc = ⊥ from h0) (show s (0 : Fin 1).succ = ⊤ from hlast)).trans
      ((topQuotientEquiv ⊥).trans QuotientGroup.quotientBot))).mp (hnil 0)
  · have hs : ∀ i, ((![⊥, ⊤] : Fin 2 → Subgroup G) i).Normal := fun i ↦ by
      fin_cases i; exacts [Subgroup.normal_bot, Subgroup.normal_top]
    refine ⟨![⊥, ⊤], hs, rfl, rfl, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
      fun i ↦ ?_⟩
    rcases Fin.eq_zero i with rfl; have := hs 0
    exact (isNilpotent_congr ((topQuotientEquiv ⊥).trans QuotientGroup.quotientBot).symm).mp hnil

/-- A finite group has Fitting height at most `2` iff $\gamma_\infty(G)$ is nilpotent. -/
theorem hasFittingHeightLe_two_iff [Finite G] :
    HasFittingHeightLe G 2 ↔ IsNilpotent (Subgroup.nilpotentResidual G) := by
  refine ⟨fun ⟨s, hs, h0, hlast, _, hnil⟩ ↦ ?_, fun hres ↦ ?_⟩
  · let N := s 1; have _ := hs 1; have _ := hs 0
    have _ := Subgroup.normal_subgroupOf (H := N) (N := ⊤)
    have hres_le : Subgroup.nilpotentResidual G ≤ N :=
      Subgroup.nilpotentResidual_le_of_isNilpotent_quotient ((isNilpotent_congr
        ((QuotientGroup.equivQuotientSubgroupOfOfEq rfl hlast).trans
          (topQuotientEquiv N))).mp (hnil 1))
    have _ : IsNilpotent N := (isNilpotent_congr
      ((QuotientGroup.equivQuotientSubgroupOfOfEq h0 rfl).trans
        (botSubgroupOfEquiv N))).mp (hnil 0)
    exact (isNilpotent_congr (Subgroup.subgroupOfEquivOfLe hres_le)).mp inferInstance
  · let R := Subgroup.nilpotentResidual G; let s : Fin 3 → Subgroup G := ![⊥, R, ⊤]
    have hs : ∀ i, (s i).Normal := fun i ↦ by
      fin_cases i
      exacts [Subgroup.normal_bot, Subgroup.instNormalNilpotentResidual, Subgroup.normal_top]
    refine ⟨s, hs, rfl, rfl, fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [s, bot_le, le_top], fun i ↦ ?_⟩
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · have := hs 0; exact (isNilpotent_congr (botSubgroupOfEquiv R).symm).mp hres
    · have := hs 1; have := Subgroup.isNilpotent_quotient_nilpotentResidual (G := G)
      exact (isNilpotent_congr (topQuotientEquiv R).symm).mp inferInstance

/-- Subgroups inherit `Group.HasFittingHeightLe`. -/
theorem HasFittingHeightLe.subgroup {k : ℕ} (hk : HasFittingHeightLe G k) (H : Subgroup G) :
    HasFittingHeightLe H k := by
  obtain ⟨s, hs, h0, hlast, hmono, hnil⟩ := hk
  let t : Fin (k + 1) → Subgroup H := fun i ↦ (s i).subgroupOf H
  have ht : ∀ i, (t i).Normal := fun i ↦ by have := hs i; infer_instance
  refine ⟨t, ht, by ext; simp [t, h0], by ext; simp [t, hlast],
    fun _ _ hij ↦ Subgroup.comap_mono (hmono hij), fun i ↦ ?_⟩
  have := hs i.castSucc; have := ht i.castSucc
  let φ : ↥(t i.succ) →* ↥(s i.succ) ⧸ (s i.castSucc).subgroupOf (s i.succ) :=
    (QuotientGroup.mk' ((s i.castSucc).subgroupOf (s i.succ))).comp
      ((H.subtype.comp (t i.succ).subtype).codRestrict (s i.succ) fun x ↦ x.2)
  have hker : φ.ker = (t i.castSucc).subgroupOf (t i.succ) := by
    ext x; simp [φ, MonoidHom.mem_ker, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]; rfl
  have := hnil i
  exact (isNilpotent_congr ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivRange φ)).symm).mp inferInstance

/-- Quotients by normal subgroups inherit `Group.HasFittingHeightLe`. -/
theorem HasFittingHeightLe.quotient {k : ℕ} (hk : HasFittingHeightLe G k)
    (N : Subgroup G) [N.Normal] : HasFittingHeightLe (G ⧸ N) k := by
  obtain ⟨s, hs, h0, hlast, hmono, hnil⟩ := hk
  let π := QuotientGroup.mk' N; have hπ := QuotientGroup.mk'_surjective N
  let t : Fin (k + 1) → Subgroup (G ⧸ N) := fun i ↦ (s i).map π
  have ht : ∀ i, (t i).Normal := fun i ↦ (hs i).map π hπ
  refine ⟨t, ht, by simp [t, h0], ?_, fun _ _ hij ↦ Subgroup.map_mono (hmono hij), fun i ↦ ?_⟩
  · rw [show t (Fin.last k) = (s (Fin.last k)).map π from rfl, hlast,
      Subgroup.map_top, MonoidHom.range_eq_top.mpr hπ]
  · have := hs i.castSucc; have := ht i.castSucc
    let ψ : ↥(s i.succ) →* ↥(t i.succ) ⧸ (t i.castSucc).subgroupOf (t i.succ) :=
      (QuotientGroup.mk' ((t i.castSucc).subgroupOf (t i.succ))).comp
        ((π.comp (s i.succ).subtype).codRestrict (t i.succ) fun x ↦ Subgroup.mem_map_of_mem π x.2)
    have hψ : Function.Surjective ψ := fun q ↦ by
      obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientGroup.mk'_surjective _ q
      obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp (show y ∈ (s i.succ).map π from hy)
      exact ⟨⟨x, hx⟩, rfl⟩
    have hle : (s i.castSucc).subgroupOf (s i.succ) ≤ ψ.ker := fun x hx ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      exact Subgroup.mem_map_of_mem π (Subgroup.mem_subgroupOf.mp hx)
    have := hnil i
    exact nilpotent_of_surjective (QuotientGroup.lift _ ψ hle) fun q ↦ by
      obtain ⟨x, rfl⟩ := hψ q; exact ⟨QuotientGroup.mk' _ x, rfl⟩

/-- A group is solvable iff it has finite Fitting height. -/
theorem isSolvable_iff_exists_hasFittingHeightLe :
    IsSolvable G ↔ ∃ k : ℕ, HasFittingHeightLe G k := by
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨_, hk⟩ ↦ hk.isSolvable⟩
  let s : Fin (n + 1) → Subgroup G := fun i ↦ Subgroup.derivedSeries G (n - i.1)
  have hs : ∀ i, (s i).Normal := fun i ↦ Subgroup.derivedSeries_normal G (n - i.1)
  refine ⟨n, s, hs, by simpa [s] using hn, by simp [s],
    fun _ _ hij ↦ Subgroup.derivedSeries_antitone G (by omega), fun i ↦ ?_⟩
  have := hs i.castSucc
  have hsub : s i.castSucc = ⁅s i.succ, s i.succ⁆ := by
    have heq : n - i.1 = (n - (i.1 + 1)) + 1 := by omega
    simp only [s, Fin.val_castSucc, Fin.val_succ, heq, Subgroup.derivedSeries_succ]
  have _ : IsMulCommutative (↥(s i.succ) ⧸ (s i.castSucc).subgroupOf (s i.succ)) := by
    rw [Subgroup.Normal.quotient_commutative_iff_commutator_le,
      ← Subgroup.map_subtype_le_map_subtype, Subgroup.map_subtype_commutator,
      Subgroup.subgroupOf_map_subtype, hsub]
    exact le_inf le_rfl (s i.succ).commutator_le_self
  infer_instance

/-- In a trivial group, the Fitting height is `0`. -/
@[simp, grind =]
theorem fittingHeight_of_subsingleton [Subsingleton G] : fittingHeight G = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl (hasFittingHeightLe_zero_iff.mpr inferInstance))

section SolvableFittingHeight

variable [hG : IsSolvable G]

/-- Any solvable group satisfies `Group.HasFittingHeightLe` at its `Group.fittingHeight`. -/
theorem hasFittingHeightLe_fittingHeight : HasFittingHeightLe G (fittingHeight G) :=
  Nat.sInf_mem (s := {k : ℕ | HasFittingHeightLe G k})
    (isSolvable_iff_exists_hasFittingHeightLe.mp hG)

/-- In a solvable group, `fittingHeight G ≤ k` iff `HasFittingHeightLe G k`. -/
theorem fittingHeight_le_iff {k : ℕ} : fittingHeight G ≤ k ↔ HasFittingHeightLe G k :=
  ⟨fun h ↦ (hasFittingHeightLe_fittingHeight).mono h, fun h ↦ Nat.sInf_le h⟩

/-- In a solvable group, `k < fittingHeight G` iff `¬ HasFittingHeightLe G k`. -/
theorem lt_fittingHeight_iff {k : ℕ} : k < fittingHeight G ↔ ¬ HasFittingHeightLe G k := by
  rw [← not_le, fittingHeight_le_iff]

/-- A solvable group has Fitting height `0` iff it is a subsingleton. -/
theorem fittingHeight_eq_zero_iff : fittingHeight G = 0 ↔ Subsingleton G := by
  rw [← Nat.le_zero, fittingHeight_le_iff, hasFittingHeightLe_zero_iff]

/-- A solvable group has Fitting height at most `1` iff it is nilpotent. -/
theorem fittingHeight_le_one_iff : fittingHeight G ≤ 1 ↔ IsNilpotent G := by
  rw [fittingHeight_le_iff, hasFittingHeightLe_one_iff]

/-- A solvable group has Fitting height `1` iff it is nontrivial and nilpotent. -/
theorem fittingHeight_eq_one_iff : fittingHeight G = 1 ↔ Nontrivial G ∧ IsNilpotent G := by
  refine ⟨fun h ↦ ⟨not_subsingleton_iff_nontrivial.mp fun hsub ↦ ?_,
      fittingHeight_le_one_iff.mp h.le⟩, fun ⟨_, hnil⟩ ↦ ?_⟩
  · have := fittingHeight_eq_zero_iff.mpr hsub; omega
  · have hle := fittingHeight_le_one_iff.mpr hnil
    have hne : fittingHeight G ≠ 0 :=
      fun h0 ↦ not_subsingleton G (fittingHeight_eq_zero_iff.mp h0)
    omega

/-- Every subgroup of a solvable group has Fitting height at most `fittingHeight G`. -/
theorem fittingHeight_subgroup_le (H : Subgroup G) : fittingHeight H ≤ fittingHeight G :=
  fittingHeight_le_iff.mpr (hasFittingHeightLe_fittingHeight.subgroup H)

/-- Every quotient of a solvable group has Fitting height at most `fittingHeight G`. -/
theorem fittingHeight_quotient_le (N : Subgroup G) [N.Normal] :
    fittingHeight (G ⧸ N) ≤ fittingHeight G :=
  fittingHeight_le_iff.mpr (hasFittingHeightLe_fittingHeight.quotient N)

end SolvableFittingHeight

end Group

/-! ### 4. Shumyatsky's characterization of Fitting height via the lower Fitting series -/

variable {G : Type*} [Group G]

/-- If `HasFittingHeightLe G k`, then `lowerFittingSeries G k = ⊥`. -/
theorem Group.HasFittingHeightLe.lowerFittingSeries_eq_bot {k : ℕ}
    (hk : Group.HasFittingHeightLe G k) : Subgroup.lowerFittingSeries G k = ⊥ := by
  obtain ⟨s, hs, h0, hlast, hmono, hnil⟩ := hk
  have hle : ∀ j : ℕ, (hj : j ≤ k) →
      Subgroup.lowerFittingSeries G j ≤ s ⟨k - j, Nat.lt_succ_of_le (Nat.sub_le k j)⟩ := by
    intro j hj; induction j with
    | zero =>
      rw [show (⟨k - 0, Nat.lt_succ_of_le (Nat.sub_le k 0)⟩ : Fin (k + 1)) = Fin.last k from
        Fin.ext (Nat.sub_zero k), hlast, Subgroup.lowerFittingSeries_zero]
    | succ j ih =>
      let i : Fin k := ⟨k - (j + 1), by omega⟩
      have hi1 : i.succ = ⟨k - j, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      let Lj := Subgroup.lowerFittingSeries G j
      let ι : ↥Lj →* ↥(s i.succ) := (Lj.subtype).codRestrict (s i.succ)
        fun x ↦ (hi1 ▸ ih (Nat.le_of_succ_le hj)) x.2
      have hcomp : (s i.succ).subtype.comp ι = Lj.subtype := by ext; rfl
      have := hs i.castSucc
      have _ := Subgroup.normal_subgroupOf (H := s i.castSucc) (N := s i.succ)
      change Subgroup.lowerFittingSeries G (j + 1) ≤ s i.castSucc
      rw [Subgroup.lowerFittingSeries_succ, ← hcomp, ← Subgroup.map_map]
      exact (Subgroup.map_mono ((Subgroup.map_nilpotentResidual_le ι).trans
        (Subgroup.nilpotentResidual_le_of_isNilpotent_quotient (hnil i)))).trans
        (Subgroup.map_subgroupOf_eq_of_le (hmono i.castSucc_le_succ)).le
  have hbot := hle k le_rfl
  rw [show (⟨k - k, Nat.lt_succ_of_le (Nat.sub_le k k)⟩ : Fin (k + 1)) = 0 from
    Fin.ext (Nat.sub_self k), h0] at hbot; exact le_bot_iff.mp hbot

/-- **Shumyatsky's lower Fitting series theorem**: in any finite group $G$,
`Subgroup.lowerFittingSeries G k = ⊥` iff `Group.HasFittingHeightLe G k`. -/
theorem Subgroup.lowerFittingSeries_eq_bot_iff_hasFittingHeightLe [Finite G] (k : ℕ) :
    Subgroup.lowerFittingSeries G k = ⊥ ↔ Group.HasFittingHeightLe G k := by
  refine ⟨fun hbot ↦ ?_, Group.HasFittingHeightLe.lowerFittingSeries_eq_bot⟩
  let s : Fin (k + 1) → Subgroup G := fun i ↦ Subgroup.lowerFittingSeries G (k - i.1)
  have hs : ∀ i, (s i).Normal := fun i ↦ Subgroup.instNormalLowerFittingSeries (k - i.1)
  refine ⟨s, hs, by simpa [s] using hbot, by simp [s],
    fun i j hij ↦ Subgroup.lowerFittingSeries_antitone G (by omega), fun i ↦ ?_⟩
  have hm1 : k - i.1 = (k - (i.1 + 1)) + 1 := by omega
  have hsub : (s i.castSucc).subgroupOf (s i.succ) = Subgroup.nilpotentResidual ↥(s i.succ) := by
    have hcast : s i.castSucc =
        (Subgroup.nilpotentResidual ↥(s i.succ)).map (s i.succ).subtype := by
      rw [show s i.castSucc = Subgroup.lowerFittingSeries G (k - i.1) from rfl, hm1,
        Subgroup.lowerFittingSeries_succ]; rfl
    rw [hcast]; ext ⟨x, hx⟩; rw [Subgroup.mem_subgroupOf, Subgroup.mem_map]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ (Subtype.ext hyx) ▸ hy, fun hx' ↦ ⟨⟨x, hx⟩, hx', rfl⟩⟩
  have := hs i.castSucc; have _ := Subgroup.normal_subgroupOf (H := s i.castSucc) (N := s i.succ)
  have : Group.IsNilpotent (↥(s i.succ) ⧸ Subgroup.nilpotentResidual ↥(s i.succ)) :=
    Subgroup.isNilpotent_quotient_nilpotentResidual
  exact (Group.isNilpotent_congr (QuotientGroup.quotientMulEquivOfEq hsub.symm)).mp inferInstance

/-- **Shumyatsky's lower Fitting series theorem** (solvability-explicit form). -/
theorem Subgroup.lowerFittingSeries_eq_bot_iff [Finite G] (k : ℕ) :
    Subgroup.lowerFittingSeries G k = ⊥ ↔ Group.IsSolvable G ∧ Group.HasFittingHeightLe G k := by
  rw [Subgroup.lowerFittingSeries_eq_bot_iff_hasFittingHeightLe]
  exact ⟨fun h ↦ ⟨h.isSolvable, h⟩, fun h ↦ h.2⟩

/-- In a finite solvable group, `Group.fittingHeight G ≤ k` iff `lowerFittingSeries G k = ⊥`. -/
theorem Group.fittingHeight_le_iff_lowerFittingSeries_eq_bot [Finite G] [Group.IsSolvable G]
    {k : ℕ} : Group.fittingHeight G ≤ k ↔ Subgroup.lowerFittingSeries G k = ⊥ := by
  rw [Group.fittingHeight_le_iff, Subgroup.lowerFittingSeries_eq_bot_iff_hasFittingHeightLe]

/-- In a finite solvable group, the lower Fitting series vanishes at `Group.fittingHeight G`. -/
@[simp, grind =]
theorem Subgroup.lowerFittingSeries_fittingHeight_eq_bot [Finite G] [Group.IsSolvable G] :
    Subgroup.lowerFittingSeries G (Group.fittingHeight G) = ⊥ :=
  Group.fittingHeight_le_iff_lowerFittingSeries_eq_bot.mp le_rfl

/-- In a finite solvable group, `k < Group.fittingHeight G` iff `lowerFittingSeries G k ≠ ⊥`. -/
theorem Group.lt_fittingHeight_iff_lowerFittingSeries_ne_bot [Finite G] [Group.IsSolvable G]
    {k : ℕ} : k < Group.fittingHeight G ↔ Subgroup.lowerFittingSeries G k ≠ ⊥ := by
  rw [Group.lt_fittingHeight_iff, ← Subgroup.lowerFittingSeries_eq_bot_iff_hasFittingHeightLe]

/-! ### 5. Concrete `[Nontrivial]` separation witnesses -/

/-- In $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$, the nilpotent residual is $\bot$. -/
theorem Subgroup.nilpotentResidual_multiplicative_zmod_four :
    Subgroup.nilpotentResidual (Multiplicative (ZMod 4)) = ⊥ :=
  Subgroup.nilpotentResidual_eq_bot_iff.mpr CommGroup.isNilpotent

/-- $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ is nontrivial and has Fitting height `1`. -/
theorem Group.fittingHeight_multiplicative_zmod_four :
    Nontrivial (Multiplicative (ZMod 4)) ∧
      Group.fittingHeight (Multiplicative (ZMod 4)) = 1 := by
  have hnt : Nontrivial (Multiplicative (ZMod 4)) :=
    ⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, fun h ↦ by
      have h01 : (0 : ZMod 4) = 1 := Multiplicative.ofAdd.injective h; revert h01; decide⟩
  exact ⟨hnt, Group.fittingHeight_eq_one_iff.mpr ⟨hnt, CommGroup.isNilpotent⟩⟩

private lemma not_isNilpotent_perm_fin_three : ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) := fun _ ↦
  PaperLib.NormalSubgroup.not_commutator_top_le_bot_alternatingGroup_fin_three (le_bot_iff.mpr
    (Subgroup.commutator_top_right_eq_bot_iff_le_center.mpr
      PaperLib.Subgroup.isMinimalNormal_alternatingGroup_fin_three.le_center_of_isNilpotent))

/-- In $\mathrm{Sym}(3)$, the nilpotent residual is $A_3$. -/
theorem Subgroup.nilpotentResidual_perm_fin_three :
    Subgroup.nilpotentResidual (Equiv.Perm (Fin 3)) = alternatingGroup (Fin 3) := by
  let R := Subgroup.nilpotentResidual (Equiv.Perm (Fin 3))
  have hle : R ≤ alternatingGroup (Fin 3) := by
    rw [← TauCeti.commutator_perm_fin_three_eq_alternatingGroup]
    exact Subgroup.nilpotentResidual_le_commutator
  have hne : R ≠ ⊥ := fun hbot ↦
    not_isNilpotent_perm_fin_three (Subgroup.nilpotentResidual_eq_bot_iff.mp hbot)
  have hdvd : Nat.card R ∣ 3 := by
    have hd := Subgroup.card_dvd_of_le hle; rwa [TauCeti.card_alternatingGroup_fin_three] at hd
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
  · exact (hne ((Subgroup.eq_bot_iff_card R).mpr h1)).elim
  · exact Subgroup.eq_of_le_of_card_ge hle
      (by rw [TauCeti.card_alternatingGroup_fin_three, h3])

/-- In $\mathrm{Sym}(3)$, `lowerFittingSeries _ 2 = ⊥`. -/
theorem Subgroup.lowerFittingSeries_two_perm_fin_three :
    Subgroup.lowerFittingSeries (Equiv.Perm (Fin 3)) 2 = ⊥ := by
  have _ : IsMulCommutative (alternatingGroup (Fin 3)) :=
    alternatingGroup.isMulCommutative_of_card_le_three (by simp)
  rw [Subgroup.lowerFittingSeries_succ, Subgroup.lowerFittingSeries_one,
    Subgroup.nilpotentResidual_perm_fin_three,
    Subgroup.nilpotentResidual_eq_bot_iff.mpr CommGroup.isNilpotent, Subgroup.map_bot]

/-- $\mathrm{Sym}(3)$ is nontrivial and has Fitting height `2`. -/
theorem Group.fittingHeight_perm_fin_three :
    Nontrivial (Equiv.Perm (Fin 3)) ∧ Group.fittingHeight (Equiv.Perm (Fin 3)) = 2 := by
  have hnt : Nontrivial (Equiv.Perm (Fin 3)) := ⟨1, Equiv.swap 0 1, by decide⟩
  have _ : Group.IsSolvable (Equiv.Perm (Fin 3)) := Equiv.Perm.isSolvable (by simp)
  have hle := Group.fittingHeight_le_iff_lowerFittingSeries_eq_bot.mpr
    Subgroup.lowerFittingSeries_two_perm_fin_three
  have hlt := Group.lt_fittingHeight_iff.mpr
    (Group.hasFittingHeightLe_one_iff.not.mpr not_isNilpotent_perm_fin_three)
  exact ⟨hnt, by omega⟩

private lemma kleinFour_le_commutator_top_alternatingGroup_fin_four :
    alternatingGroup.kleinFour (Fin 4) ≤
      ⁅(alternatingGroup.kleinFour (Fin 4) : Subgroup (alternatingGroup (Fin 4))), ⊤⁆ := by
  let H : Subgroup (alternatingGroup (Fin 4)) :=
    ⁅(alternatingGroup.kleinFour (Fin 4) : Subgroup (alternatingGroup (Fin 4))), ⊤⁆
  let v : Fin 3 → alternatingGroup (Fin 4) := fun m ↦
    ⟨TauCeti.symmetricGroupFourMatching m,
      TauCeti.symmetricGroupFourMatching_mem_alternatingGroup m⟩
  let c3 : alternatingGroup (Fin 4) :=
    ⟨[0, 1, 2].formPerm, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have hv_mem : ∀ m, v m ∈ alternatingGroup.kleinFour (Fin 4) := fun m ↦ by
    have hk : (v m : Equiv.Perm (Fin 4)) ∈ TauCeti.symmetricGroupFourMatchingHom.ker :=
      TauCeti.mem_ker_symmetricGroupFourMatchingHom_iff.mpr (Or.inr ⟨m, rfl⟩)
    rw [TauCeti.ker_symmetricGroupFourMatchingHom, Subgroup.mem_map] at hk
    obtain ⟨g, hg, hge⟩ := hk; exact (Subtype.ext hge) ▸ hg
  have hv : ∀ m : Fin 3, ⁅v (m + 1), c3⁆ = v m := fun m ↦ Subtype.ext <| by
    rw [commutatorElement_def]; dsimp [v, c3]
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> simp only
      [Fin.reduceAdd, TauCeti.symmetricGroupFourMatching_zero,
        TauCeti.symmetricGroupFourMatching_one, TauCeti.symmetricGroupFourMatching_two] <;> decide
  intro g hg
  have hk : (g : Equiv.Perm (Fin 4)) ∈ TauCeti.symmetricGroupFourMatchingHom.ker := by
    rw [TauCeti.ker_symmetricGroupFourMatchingHom]; exact Subgroup.mem_map_of_mem _ hg
  rcases TauCeti.mem_ker_symmetricGroupFourMatchingHom_iff.mp hk with h1 | ⟨m, hm⟩
  · rw [show g = 1 from Subtype.ext h1]; exact H.one_mem
  · exact (Subtype.ext hm : g = v m) ▸ hv m ▸
      Subgroup.commutator_mem_commutator (hv_mem (m + 1)) (Subgroup.mem_top _)

/-- In $A_4$, the nilpotent residual is the Klein four-subgroup $V_4$. -/
theorem Subgroup.nilpotentResidual_alternatingGroup_fin_four :
    Subgroup.nilpotentResidual (alternatingGroup (Fin 4)) =
      alternatingGroup.kleinFour (Fin 4) := by
  refine le_antisymm ?_ ?_
  · rw [alternatingGroup.kleinFour_eq_commutator (by simp)]
    exact Subgroup.nilpotentResidual_le_commutator
  · rw [Subgroup.nilpotentResidual_eq_iInf_lowerCentralSeries]
    refine le_iInf fun n ↦ ?_
    induction n with
    | zero => exact le_top
    | succ n ih =>
      rw [Subgroup.lowerCentralSeries_succ]
      exact kleinFour_le_commutator_top_alternatingGroup_fin_four.trans
        (Subgroup.commutator_mono_left ih)

/-- In $\mathrm{Sym}(4)$, the nilpotent residual is $A_4$. -/
theorem Subgroup.nilpotentResidual_perm_fin_four :
    Subgroup.nilpotentResidual (Equiv.Perm (Fin 4)) = alternatingGroup (Fin 4) := by
  refine le_antisymm ?_ fun g hg ↦ ?_
  · have _ : IsCyclic (Equiv.Perm (Fin 4) ⧸ alternatingGroup (Fin 4)) := isCyclic_of_prime_card
      (by simpa [Subgroup.index_eq_card] using alternatingGroup.index_eq_two (α := Fin 4))
    exact Subgroup.nilpotentResidual_le_of_isNilpotent_quotient CommGroup.isNilpotent
  · let f := TauCeti.symmetricGroupFourMatchingHom
    let R := Subgroup.nilpotentResidual (Equiv.Perm (Fin 4))
    have hker_le : f.ker ≤ R := by
      rw [TauCeti.ker_symmetricGroupFourMatchingHom,
        ← Subgroup.nilpotentResidual_alternatingGroup_fin_four]
      exact Subgroup.map_nilpotentResidual_le_of_le (alternatingGroup (Fin 4))
    have hmap : R.map f = alternatingGroup (Fin 3) := by
      rw [Subgroup.map_nilpotentResidual_of_surjective
          TauCeti.symmetricGroupFourMatchingHom_surjective,
        Subgroup.nilpotentResidual_perm_fin_three]
    obtain ⟨r, hrR, hfr⟩ := Subgroup.mem_map.mp (show f g ∈ R.map f by
      rw [hmap, ← TauCeti.map_alternatingGroup_symmetricGroupFourMatchingHom]
      exact Subgroup.mem_map_of_mem f hg)
    have hker : g * r⁻¹ ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hfr, mul_inv_cancel]
    simpa using R.mul_mem (hker_le hker) hrR

/-- In $\mathrm{Sym}(4)$, `lowerFittingSeries _ 2` is the image of $V_4$. -/
theorem Subgroup.lowerFittingSeries_two_perm_fin_four :
    Subgroup.lowerFittingSeries (Equiv.Perm (Fin 4)) 2 =
      (alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype := by
  rw [Subgroup.lowerFittingSeries_succ, Subgroup.lowerFittingSeries_one,
    Subgroup.nilpotentResidual_perm_fin_four,
    Subgroup.nilpotentResidual_alternatingGroup_fin_four]

/-- In $\mathrm{Sym}(4)$, `lowerFittingSeries _ 3 = ⊥`. -/
theorem Subgroup.lowerFittingSeries_three_perm_fin_four :
    Subgroup.lowerFittingSeries (Equiv.Perm (Fin 4)) 3 = ⊥ := by
  have _ := alternatingGroup.kleinFour_isKleinFour (α := Fin 4) (by simp)
  have _ : IsMulCommutative (alternatingGroup.kleinFour (Fin 4)) := IsKleinFour.isMulCommutative
  let L2 := Subgroup.lowerFittingSeries (Equiv.Perm (Fin 4)) 2
  have hL2 : Group.IsNilpotent L2 := (Group.isNilpotent_congr
    (((alternatingGroup.kleinFour (Fin 4)).equivMapOfInjective
        (alternatingGroup (Fin 4)).subtype (alternatingGroup (Fin 4)).subtype_injective).trans
      (MulEquiv.subgroupCongr Subgroup.lowerFittingSeries_two_perm_fin_four.symm))).mp
    CommGroup.isNilpotent
  rw [Subgroup.lowerFittingSeries_succ]
  change (Subgroup.nilpotentResidual L2).map L2.subtype = ⊥
  rw [Subgroup.nilpotentResidual_eq_bot_iff.mpr hL2, Subgroup.map_bot]

/-- $\mathrm{Sym}(4)$ is nontrivial and has Fitting height `3`. -/
theorem Group.fittingHeight_perm_fin_four :
    Nontrivial (Equiv.Perm (Fin 4)) ∧ Group.fittingHeight (Equiv.Perm (Fin 4)) = 3 := by
  have hnt : Nontrivial (Equiv.Perm (Fin 4)) := ⟨1, Equiv.swap 0 1, by decide⟩
  have _ : Group.IsSolvable (Equiv.Perm (Fin 4)) := Equiv.Perm.isSolvable (by simp)
  have hle := Group.fittingHeight_le_iff_lowerFittingSeries_eq_bot.mpr
    Subgroup.lowerFittingSeries_three_perm_fin_four
  have hlt : 2 < Group.fittingHeight (Equiv.Perm (Fin 4)) := by
    rw [Group.lt_fittingHeight_iff_lowerFittingSeries_ne_bot,
      Subgroup.lowerFittingSeries_two_perm_fin_four, ne_eq,
      Subgroup.map_eq_bot_iff_of_injective _ (alternatingGroup (Fin 4)).subtype_injective]
    intro hbot
    have hc : Nat.card ↥(alternatingGroup.kleinFour (Fin 4)) = 1 := hbot ▸ Subgroup.card_bot
    rw [alternatingGroup.kleinFour_card_of_card_eq_four (by simp)] at hc; omega
  exact ⟨hnt, by omega⟩

/-- In $A_5$, the nilpotent residual is $\top$. -/
theorem Subgroup.nilpotentResidual_alternatingGroup_fin_five :
    Subgroup.nilpotentResidual (alternatingGroup (Fin 5)) = ⊤ := by
  have _ := alternatingGroup.isSimpleGroup (α := Fin 5) (by simp)
  exact (Subgroup.instNormalNilpotentResidual (G := alternatingGroup (Fin 5))).eq_bot_or_eq_top
    |>.resolve_left fun hbot ↦ alternatingGroup.not_isSolvable_fin_five
      (@Group.IsNilpotent.to_isSolvable _ _ (Subgroup.nilpotentResidual_eq_bot_iff.mp hbot))

/-- In $A_5$, the lower Fitting series stabilizes at $\top$. -/
theorem Subgroup.lowerFittingSeries_alternatingGroup_fin_five (k : ℕ) :
    Subgroup.lowerFittingSeries (alternatingGroup (Fin 5)) k = ⊤ := by
  induction k with
  | zero => exact Subgroup.lowerFittingSeries_zero _
  | succ k ih =>
    let L := Subgroup.lowerFittingSeries (alternatingGroup (Fin 5)) k
    let e : L ≃* alternatingGroup (Fin 5) := (MulEquiv.subgroupCongr ih).trans Subgroup.topEquiv
    have hres : Subgroup.nilpotentResidual L = ⊤ := by
      rw [← Subgroup.comap_map_eq_self_of_injective (f := (e : L →* alternatingGroup (Fin 5)))
          e.injective (Subgroup.nilpotentResidual L), e.map_nilpotentResidual,
        Subgroup.nilpotentResidual_alternatingGroup_fin_five, Subgroup.comap_top]
    rw [Subgroup.lowerFittingSeries_succ]
    change (Subgroup.nilpotentResidual L).map L.subtype = ⊤
    rw [hres, Subgroup.map_top, Subgroup.range_subtype]; exact ih

/-- In $A_5$, every term of the lower Fitting series is nontrivial ($\ne \bot$). -/
theorem Subgroup.lowerFittingSeries_ne_bot_alternatingGroup_fin_five (k : ℕ) :
    Nontrivial (alternatingGroup (Fin 5)) ∧
      Subgroup.lowerFittingSeries (alternatingGroup (Fin 5)) k ≠ ⊥ := by
  have _ := alternatingGroup.isSimpleGroup (α := Fin 5) (by simp)
  rw [Subgroup.lowerFittingSeries_alternatingGroup_fin_five]; exact ⟨inferInstance, top_ne_bot⟩

/-- The simple group $A_5$ fails `Group.HasFittingHeightLe` for every $k \in \mathbb{N}$. -/
theorem Group.not_hasFittingHeightLe_alternatingGroup_fin_five (k : ℕ) :
    Nontrivial (alternatingGroup (Fin 5)) ∧
      ¬ Group.HasFittingHeightLe (alternatingGroup (Fin 5)) k := by
  have _ := alternatingGroup.isSimpleGroup (α := Fin 5) (by simp)
  exact ⟨inferInstance, fun h ↦ alternatingGroup.not_isSolvable_fin_five h.isSolvable⟩
