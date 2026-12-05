module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Instances.AddCircle.Real
import PaperLib.Geometry.Convex.ConeSubgroup.DualSubgroup
import PaperLib.Geometry.Convex.ConeSubgroup.Pairing
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Instances.Discrete

/-!
# Closed Subgroups, Character-Lattice Duality, and Isotropy Families of Compact Tori

This module develops the closed-subgroup lattice and isotropy-family foundations for a compact
torus `T^r = (ℝ / ℤ)^r` of arbitrary rank `r : ℕ`, as used in rational torus-equivariant
algebraic topology and Greenlees's algebraic models.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.CompactTorus`: the compact torus `T^r = (ℝ /
  ℤ)^r`
  realized via Mathlib's `UnitAddTorus (Fin r)`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.CharacterLattice`: the character lattice
  `X^*(T^r) = (Fin r → ℤ)`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.ClosedTorusSubgroup`: the complete lattice of
  closed additive subgroups `K ≤ T^r`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.latticeSaturation` and
  `PaperLib.AlgebraicTopology.GreenleesRationalTorus.ClosedTorusSubgroup.identityComponent`:
  saturation
  `L^{sat}` of a character sublattice and the corresponding identity component `K⁰ ≤ K`, with
  finite component-group dual `L^{sat} / L`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.IsotropyFamily`,
  `PaperLib.AlgebraicTopology.GreenleesRationalTorus.dimFiltration`, and
  `PaperLib.AlgebraicTopology.GreenleesRationalTorus.IsAdjacentIsotropyPair`: downward-closed
  isotropy
  families `ℱ`, the dimension filtration `ℱ_{≤ d}`, and adjacent pairs `ℱ' ⊂ ℱ` differing by a
  singleton `{K}`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.ConnectedTorusSubgroup` and
  `PaperLib.AlgebraicTopology.GreenleesRationalTorus.ZariskiSpecializes`: connected closed subgroups
  with
  their Zariski-type specialization preorder.

## Main results

- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.torusSubgroup_characterLattice_duality`:
  Pontryagin
  order-reversing duality between closed subgroups `K ≤ T^r` and character sublattices
  `L ≤ X^*(T^r)`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.adjacentIsotropyPair_geometricSlice_isolate`:
  characterization of adjacent isotropy pairs `ℱ' ⊂ ℱ` isolating a single maximal subgroup `K`
  in `ℱ` with geometric-slice support `ℱ \ ℱ' = {K}`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.zariskiSpecialization_chain_length_le_rank`:
  every
  strict Zariski specialization chain of connected closed subgroups of `T^r` has length at most
  `r`, with sharpness witnessed by the standard coordinate flag.

## References

- J. P. C. Greenlees, *Rational `S¹`-equivariant stable homotopy theory*, Mem. Amer. Math. Soc.
  138 (1999), no. 661.
- J. P. C. Greenlees, *Rational torus-equivariant stable homotopy I: Calculating groups of
  `G`-equivariant homotopy classes*, J. Pure Appl. Algebra 212 (2008), 72–98.
- T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8 (1987).
-/

namespace PaperLib.AlgebraicTopology.GreenleesRationalTorus

public section

/-! ### Compact Torus, Character Lattice, and Pontryagin Pairing -/

/-- The compact torus `T^r = (ℝ / ℤ)^r` of rank `r`. -/
abbrev CompactTorus (r : ℕ) : Type := UnitAddTorus (Fin r)

/-- The character lattice `X^*(T^r) ≅ ℤ^r` of the compact torus `T^r`. -/
abbrev CharacterLattice (r : ℕ) : Type := Fin r → ℤ

/-- The canonical bilinear Pontryagin pairing `X^*(T^r) × T^r → ℝ / ℤ` sending
`(χ, t) ↦ ∑ i, χ(i) • t(i)`. -/
def torusCharacterPairing (r : ℕ) (χ : CharacterLattice r) (t : CompactTorus r) :
    UnitAddCircle :=
  ∑ i : Fin r, (χ i) • t i

/-- Definitional formula for `torusCharacterPairing`. -/
theorem torusCharacterPairing_def (r : ℕ) (χ : CharacterLattice r) (t : CompactTorus r) :
    torusCharacterPairing r χ t = ∑ i : Fin r, (χ i) • t i := by rfl

@[simp] theorem torusCharacterPairing_zero_left (r : ℕ) (t : CompactTorus r) :
    torusCharacterPairing r 0 t = 0 := by simp [torusCharacterPairing_def]

@[simp] theorem torusCharacterPairing_zero_right (r : ℕ) (χ : CharacterLattice r) :
    torusCharacterPairing r χ 0 = 0 := by simp [torusCharacterPairing_def]

@[simp] theorem torusCharacterPairing_add_left (r : ℕ) (χ₁ χ₂ : CharacterLattice r)
    (t : CompactTorus r) :
    torusCharacterPairing r (χ₁ + χ₂) t =
      torusCharacterPairing r χ₁ t + torusCharacterPairing r χ₂ t := by
  simp [torusCharacterPairing_def, add_zsmul, Finset.sum_add_distrib]

@[simp] theorem torusCharacterPairing_add_right (r : ℕ) (χ : CharacterLattice r)
    (t₁ t₂ : CompactTorus r) :
    torusCharacterPairing r χ (t₁ + t₂) =
      torusCharacterPairing r χ t₁ + torusCharacterPairing r χ t₂ := by
  simp [torusCharacterPairing_def, smul_add, Finset.sum_add_distrib]

@[simp] theorem torusCharacterPairing_neg_left (r : ℕ) (χ : CharacterLattice r)
    (t : CompactTorus r) :
    torusCharacterPairing r (-χ) t = -torusCharacterPairing r χ t := by
  simp [torusCharacterPairing_def, Finset.sum_neg_distrib]

@[simp] theorem torusCharacterPairing_neg_right (r : ℕ) (χ : CharacterLattice r)
    (t : CompactTorus r) :
    torusCharacterPairing r χ (-t) = -torusCharacterPairing r χ t := by
  simp [torusCharacterPairing_def, Finset.sum_neg_distrib]

theorem torusCharacterPairing_zsmul_left (r : ℕ) (n : ℤ) (χ : CharacterLattice r)
    (t : CompactTorus r) :
    torusCharacterPairing r (n • χ) t = n • torusCharacterPairing r χ t := by
  simp [torusCharacterPairing_def, Finset.smul_sum, mul_zsmul]

@[simp] theorem torusCharacterPairing_zsmul_right (r : ℕ) (n : ℤ) (χ : CharacterLattice r)
    (t : CompactTorus r) :
    torusCharacterPairing r χ (n • t) = n • torusCharacterPairing r χ t := by
  simp [torusCharacterPairing_def, Finset.smul_sum, zsmul_comm]

/-- For each character `χ : X^*(T^r)`, the evaluation map `t ↦ ⟨χ, t⟩` is continuous on `T^r`. -/
@[fun_prop]
theorem continuous_torusCharacterPairing_right (r : ℕ) (χ : CharacterLattice r) :
    Continuous (fun t : CompactTorus r ↦ torusCharacterPairing r χ t) := by
  unfold torusCharacterPairing; fun_prop

/-- The annihilator in `T^r` of a character sublattice `L ≤ X^*(T^r)`. -/
def torusAnnihilator (r : ℕ) (L : AddSubgroup (CharacterLattice r)) :
    AddSubgroup (CompactTorus r) where
  carrier := { t : CompactTorus r | ∀ χ ∈ L, torusCharacterPairing r χ t = 0 }
  zero_mem' _ _ := by simp
  add_mem' ht₁ ht₂ χ hχ := by rw [torusCharacterPairing_add_right, ht₁ χ hχ, ht₂ χ hχ, add_zero]
  neg_mem' ht χ hχ := by rw [torusCharacterPairing_neg_right, ht χ hχ, neg_zero]

/-- Membership characterization for `torusAnnihilator`. -/
theorem mem_torusAnnihilator_iff {r : ℕ} {L : AddSubgroup (CharacterLattice r)}
    {t : CompactTorus r} :
    t ∈ torusAnnihilator r L ↔ ∀ χ ∈ L, torusCharacterPairing r χ t = 0 := by rfl

/-- Every character-lattice annihilator in `T^r` is a closed subgroup. -/
theorem isClosed_torusAnnihilator (r : ℕ) (L : AddSubgroup (CharacterLattice r)) :
    IsClosed (torusAnnihilator r L : Set (CompactTorus r)) := by
  have hset : (torusAnnihilator r L : Set (CompactTorus r)) =
      ⋂ χ : L, (fun t : CompactTorus r ↦ torusCharacterPairing r χ.1 t) ⁻¹' {0} := by
    ext t; simp [mem_torusAnnihilator_iff]
  rw [hset]
  exact isClosed_iInter fun χ ↦
    isClosed_singleton.preimage (continuous_torusCharacterPairing_right r χ.1)

/-- The character annihilator `K^⊥ ≤ X^*(T^r)` of a subgroup `K ≤ T^r`. -/
def characterAnnihilator (r : ℕ) (K : AddSubgroup (CompactTorus r)) :
    AddSubgroup (CharacterLattice r) where
  carrier := { χ : CharacterLattice r | ∀ t ∈ K, torusCharacterPairing r χ t = 0 }
  zero_mem' _ _ := by simp
  add_mem' h₁ h₂ t ht := by rw [torusCharacterPairing_add_left, h₁ t ht, h₂ t ht, add_zero]
  neg_mem' h t ht := by rw [torusCharacterPairing_neg_left, h t ht, neg_zero]

/-- Membership characterization for `characterAnnihilator`. -/
theorem mem_characterAnnihilator_iff {r : ℕ} {K : AddSubgroup (CompactTorus r)}
    {χ : CharacterLattice r} :
    χ ∈ characterAnnihilator r K ↔ ∀ t ∈ K, torusCharacterPairing r χ t = 0 := by rfl

/-- Antitone Galois-connection adjunction between `torusAnnihilator` and `characterAnnihilator`. -/
theorem le_characterAnnihilator_iff {r : ℕ} {L : AddSubgroup (CharacterLattice r)}
    {K : AddSubgroup (CompactTorus r)} :
    L ≤ characterAnnihilator r K ↔ K ≤ torusAnnihilator r L :=
  ⟨fun h _ ht _ hχ ↦ h hχ _ ht, fun h _ hχ _ ht ↦ h ht _ hχ⟩

theorem torusAnnihilator_anti {r : ℕ} {L₁ L₂ : AddSubgroup (CharacterLattice r)} (h : L₁ ≤ L₂) :
    torusAnnihilator r L₂ ≤ torusAnnihilator r L₁ :=
  fun _ ht χ hχ ↦ ht χ (h hχ)

theorem characterAnnihilator_anti {r : ℕ} {K₁ K₂ : AddSubgroup (CompactTorus r)} (h : K₁ ≤ K₂) :
    characterAnnihilator r K₂ ≤ characterAnnihilator r K₁ :=
  fun _ hχ t ht ↦ hχ t (h ht)

@[simp]
theorem torusAnnihilator_bot (r : ℕ) : torusAnnihilator r ⊥ = ⊤ := by
  ext t; simp only [mem_torusAnnihilator_iff, AddSubgroup.mem_bot, AddSubgroup.mem_top, iff_true]
  intro χ hχ; subst hχ; simp

@[simp]
theorem characterAnnihilator_bot (r : ℕ) : characterAnnihilator r ⊥ = ⊤ := by
  ext χ
  simp only [mem_characterAnnihilator_iff, AddSubgroup.mem_bot, AddSubgroup.mem_top, iff_true]
  intro t ht; subst ht; simp

/-! ### Closed Subgroup Lattice `𝒮(T^r)` and Pontryagin Duality -/

/-- A closed additive subgroup `K ≤ T^r` of the compact torus of rank `r`. -/
@[ext]
structure ClosedTorusSubgroup (r : ℕ) where
  /-- The underlying additive subgroup of `T^r`. -/
  subgroup : AddSubgroup (CompactTorus r)
  /-- Topological closedness of `subgroup` inside `T^r`. -/
  isClosed : IsClosed (subgroup : Set (CompactTorus r))

/-- Construct a closed subgroup of `T^r` from a character sublattice via its annihilator. -/
def ClosedTorusSubgroup.ofCharacterSubgroup (r : ℕ)
    (L : AddSubgroup (CharacterLattice r)) : ClosedTorusSubgroup r :=
  ⟨torusAnnihilator r L, isClosed_torusAnnihilator r L⟩

@[simp]
theorem ClosedTorusSubgroup.ofCharacterSubgroup_subgroup (r : ℕ)
    (L : AddSubgroup (CharacterLattice r)) :
    (ClosedTorusSubgroup.ofCharacterSubgroup r L).subgroup = torusAnnihilator r L := by rfl

instance instCompleteLatticeClosedTorusSubgroup (r : ℕ) :
    CompleteLattice (ClosedTorusSubgroup r) where
  le K₁ K₂ := K₁.subgroup ≤ K₂.subgroup
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := ClosedTorusSubgroup.ext (le_antisymm h₁ h₂)
  sup K₁ K₂ := ⟨(K₁.subgroup ⊔ K₂.subgroup).topologicalClosure,
    (K₁.subgroup ⊔ K₂.subgroup).isClosed_topologicalClosure⟩
  le_sup_left _ _ := le_trans le_sup_left (AddSubgroup.le_topologicalClosure _)
  le_sup_right _ _ := le_trans le_sup_right (AddSubgroup.le_topologicalClosure _)
  sup_le _ _ K₃ h₁ h₂ :=
    AddSubgroup.topologicalClosure_minimal _ (sup_le h₁ h₂) K₃.isClosed
  inf K₁ K₂ := ⟨K₁.subgroup ⊓ K₂.subgroup, K₁.isClosed.inter K₂.isClosed⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  sSup S := ⟨(⨆ K ∈ S, K.subgroup).topologicalClosure,
    (⨆ K ∈ S, K.subgroup).isClosed_topologicalClosure⟩
  isLUB_sSup S :=
    ⟨fun _ hK ↦ le_trans (le_biSup (fun M : ClosedTorusSubgroup r ↦ M.subgroup) hK)
      (AddSubgroup.le_topologicalClosure _),
     fun M hM ↦ AddSubgroup.topologicalClosure_minimal _ (iSup₂_le fun _ hK ↦ hM hK) M.isClosed⟩
  sInf S := ⟨⨅ K ∈ S, K.subgroup, by
    rw [AddSubgroup.coe_iInf]
    refine isClosed_iInter fun K ↦ ?_
    rw [AddSubgroup.coe_iInf]; exact isClosed_iInter fun _ ↦ K.isClosed⟩
  isGLB_sInf S :=
    ⟨fun _ hK ↦ biInf_le (fun M : ClosedTorusSubgroup r ↦ M.subgroup) hK,
     fun M hM ↦ show M.subgroup ≤ ⨅ K ∈ S, K.subgroup from
       le_iInf fun _ ↦ le_iInf fun hK ↦ hM hK⟩
  top := ⟨⊤, isClosed_univ⟩
  le_top _ := le_top
  bot := ⟨⊥, isClosed_singleton⟩
  bot_le _ := bot_le

@[simp]
theorem ClosedTorusSubgroup.le_iff {r : ℕ} {K₁ K₂ : ClosedTorusSubgroup r} :
    K₁ ≤ K₂ ↔ K₁.subgroup ≤ K₂.subgroup := by rfl

@[simp]
theorem ClosedTorusSubgroup.bot_subgroup (r : ℕ) :
    (⊥ : ClosedTorusSubgroup r).subgroup = ⊥ := by rfl

@[simp]
theorem ClosedTorusSubgroup.top_subgroup (r : ℕ) :
    (⊤ : ClosedTorusSubgroup r).subgroup = ⊤ := by rfl

@[simp]
theorem ClosedTorusSubgroup.inf_subgroup {r : ℕ} (K₁ K₂ : ClosedTorusSubgroup r) :
    (K₁ ⊓ K₂).subgroup = K₁.subgroup ⊓ K₂.subgroup := by rfl

/-! #### Internal Euclidean Lift Helpers for Pontryagin Duality -/

private def torusQuotientHom (r : ℕ) : (Fin r → ℝ) →+ CompactTorus r where
  toFun x i := (x i : UnitAddCircle)
  map_zero' := by ext; simp
  map_add' _ _ := by ext i; simp

private theorem continuous_torusQuotientHom (r : ℕ) : Continuous (torusQuotientHom r) :=
  continuous_pi fun i ↦ (QuotientAddGroup.continuous_mk).comp (continuous_apply i)

private theorem surjective_torusQuotientHom (r : ℕ) : Function.Surjective (torusQuotientHom r) := by
  intro t; choose x hx using fun i ↦ QuotientAddGroup.mk_surjective (t i); exact ⟨x, funext hx⟩

private def intCastHom (r : ℕ) : CharacterLattice r →+ (Fin r → ℝ) where
  toFun χ i := (χ i : ℝ)
  map_zero' := by ext i; simp
  map_add' _ _ := by ext i; simp

private theorem injective_intCastHom (r : ℕ) : Function.Injective (intCastHom r) := by
  intro _ _ h; ext i; exact Int.cast_injective (congr_fun h i)

private def intLatticeReal (r : ℕ) : AddSubgroup (Fin r → ℝ) := (intCastHom r).range

private theorem mem_intLatticeReal_iff {r : ℕ} {x : Fin r → ℝ} :
    x ∈ intLatticeReal r ↔ ∀ i, ∃ z : ℤ, x i = (z : ℝ) :=
  ⟨fun ⟨χ, h⟩ i ↦ ⟨χ i, (congr_fun h i).symm⟩,
   fun h ↦ let ⟨χ, hχ⟩ := Classical.axiomOfChoice h; ⟨χ, funext fun i ↦ (hχ i).symm⟩⟩

private theorem torusCharacterPairing_quotient_eq_zero_iff (r : ℕ) (χ : CharacterLattice r)
    (x : Fin r → ℝ) :
    torusCharacterPairing r χ (torusQuotientHom r x) = 0 ↔
      ∃ z : ℤ, ConeSubgroup.dotPairing r (intCastHom r χ) x = (z : ℝ) := by
  have hsum : torusCharacterPairing r χ (torusQuotientHom r x) =
      (((∑ i : Fin r, (χ i : ℝ) * x i : ℝ) : UnitAddCircle)) := by
    rw [torusCharacterPairing_def]
    have hterm : ∀ i : Fin r, (χ i) • (torusQuotientHom r x i) =
        QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)) ((χ i : ℝ) * x i) := fun i ↦ by
      change (χ i) • (QuotientAddGroup.mk (x i) : UnitAddCircle) =
        (QuotientAddGroup.mk ((χ i : ℝ) * x i) : UnitAddCircle)
      rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
    simp_rw [hterm, ← map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))]; rfl
  rw [hsum, ConeSubgroup.dotPairing_apply]
  change (QuotientAddGroup.mk (∑ i : Fin r, (χ i : ℝ) * x i) : UnitAddCircle) = 0 ↔
    ∃ z : ℤ, ∑ i : Fin r, (χ i : ℝ) * x i = (z : ℝ)
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, by simpa [zsmul_eq_mul] using hz.symm⟩,
    fun ⟨z, hz⟩ ↦ ⟨z, by simpa [zsmul_eq_mul] using hz.symm⟩⟩

private theorem intDual_intLatticeReal (r : ℕ) :
    ConeSubgroup.intDual (ConeSubgroup.dotPairing r) (intLatticeReal r) = intLatticeReal r := by
  ext y
  rw [ConeSubgroup.mem_intDual_iff, mem_intLatticeReal_iff]
  constructor
  · intro hy i
    obtain ⟨z, hz⟩ := hy (intCastHom r (Pi.single i 1)) ⟨Pi.single i 1, rfl⟩
    refine ⟨z, ?_⟩
    rw [← hz, ConeSubgroup.dotPairing_apply]; simp [intCastHom, Pi.single_apply]
  · intro hy x hx
    obtain ⟨χ, rfl⟩ := hx
    choose ψ hψ using hy
    refine ⟨∑ i : Fin r, χ i * ψ i, ?_⟩
    rw [ConeSubgroup.dotPairing_apply]; simp [intCastHom, hψ]

private theorem isClosed_intCastHom_map (r : ℕ) (L : AddSubgroup (CharacterLattice r)) :
    IsClosed ((L.map (intCastHom r)) : Set (Fin r → ℝ)) := by
  have hsub : ((L.map (intCastHom r)) : Set (Fin r → ℝ)) ⊆
      (intLatticeReal r : Set (Fin r → ℝ)) := by rintro _ ⟨χ, _, rfl⟩; exact ⟨χ, rfl⟩
  have hdisc : ∀ x ∈ (intLatticeReal r : Set (Fin r → ℝ)),
      ∃ U : Set (Fin r → ℝ), IsOpen U ∧ U ∩ (intLatticeReal r : Set (Fin r → ℝ)) = {x} := by
    intro x hx
    refine ⟨Metric.ball x (1 / 2), Metric.isOpen_ball, ?_⟩
    ext y; simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hdist, hy⟩
      rw [dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)] at hdist
      ext i
      obtain ⟨zx, hzx⟩ := mem_intLatticeReal_iff.mp hx i
      obtain ⟨zy, hzy⟩ := mem_intLatticeReal_iff.mp hy i
      have hi := hdist i; rw [Real.dist_eq, hzx, hzy] at hi
      have hdiff : |(zy - zx : ℤ)| < (1 : ℝ) := by
        have h2 : ((zy - zx : ℤ) : ℝ) = (zy : ℝ) - (zx : ℝ) := by push_cast; ring
        rw [← h2] at hi; exact lt_trans (by exact_mod_cast hi) (by norm_num)
      have hzero : (zy - zx : ℤ) = 0 := by
        by_contra hne
        have h1r : (1 : ℝ) ≤ (|zy - zx| : ℤ) := by exact_mod_cast Int.one_le_abs hne
        linarith
      rw [hzy, hzx, sub_eq_zero.mp hzero]
    · rintro rfl; exact ⟨by simp, hx⟩
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  by_cases hyInt : y ∈ (intLatticeReal r : Set (Fin r → ℝ))
  · obtain ⟨U, hUopen, hUinter⟩ := hdisc y hyInt
    have hyU : y ∈ U := (by simp [hUinter] : y ∈ U ∩ (intLatticeReal r : Set (Fin r → ℝ))).1
    refine Filter.mem_of_superset (hUopen.mem_nhds hyU) fun z hzU hzL ↦ ?_
    have hzy : z = y := by
      have : z ∈ U ∩ (intLatticeReal r : Set (Fin r → ℝ)) := ⟨hzU, hsub hzL⟩
      rwa [hUinter] at this
    exact hy (hzy ▸ hzL)
  · have hclosedInt : IsClosed (intLatticeReal r : Set (Fin r → ℝ)) := by
      rw [← intDual_intLatticeReal r]
      exact ConeSubgroup.isClosed_intDual (ConeSubgroup.continuousPerfectPairing_dotPairing r) _
    exact Filter.mem_of_superset (hclosedInt.isOpen_compl.mem_nhds hyInt)
      fun _ hz hzL ↦ hz (hsub hzL)

private theorem intDual_comap_eq_map_characterAnnihilator (r : ℕ)
    (K : AddSubgroup (CompactTorus r)) :
    ConeSubgroup.intDual (ConeSubgroup.dotPairing r) (K.comap (torusQuotientHom r)) =
      (characterAnnihilator r K).map (intCastHom r) := by
  have hint_le : intLatticeReal r ≤ K.comap (torusQuotientHom r) := by
    rintro x ⟨χ, rfl⟩
    change torusQuotientHom r (intCastHom r χ) ∈ K
    have hzero : torusQuotientHom r (intCastHom r χ) = 0 := by
      ext i; change (QuotientAddGroup.mk (χ i : ℝ) : UnitAddCircle) = 0
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
      exact ⟨χ i, by simp [zsmul_eq_mul]⟩
    rw [hzero]; exact K.zero_mem
  ext y; constructor
  · intro hy
    obtain ⟨χ, rfl⟩ : y ∈ intLatticeReal r :=
      intDual_intLatticeReal r ▸ ConeSubgroup.intDual_anti hint_le hy
    refine ⟨χ, ?_, rfl⟩
    change χ ∈ characterAnnihilator r K; rw [mem_characterAnnihilator_iff]
    intro t ht
    obtain ⟨x, rfl⟩ := surjective_torusQuotientHom r t
    rw [torusCharacterPairing_quotient_eq_zero_iff]
    obtain ⟨z, hz⟩ := (ConeSubgroup.mem_intDual_iff.mp hy) x ht
    exact ⟨z, by rw [ConeSubgroup.dotPairing_apply] at hz ⊢; simpa [mul_comm] using hz⟩
  · rintro ⟨χ, hχ, rfl⟩
    rw [ConeSubgroup.mem_intDual_iff]
    intro x hx
    obtain ⟨z, hz⟩ := (torusCharacterPairing_quotient_eq_zero_iff r χ x).mp
      ((mem_characterAnnihilator_iff.mp hχ) (torusQuotientHom r x) hx)
    exact ⟨z, by rw [ConeSubgroup.dotPairing_apply] at hz ⊢; simpa [mul_comm] using hz⟩

private theorem intDual_map_eq_comap_torusAnnihilator (r : ℕ)
    (L : AddSubgroup (CharacterLattice r)) :
    ConeSubgroup.intDual (ConeSubgroup.dotPairing r) (L.map (intCastHom r)) =
      (torusAnnihilator r L).comap (torusQuotientHom r) := by
  ext x
  rw [ConeSubgroup.mem_intDual_iff, AddSubgroup.mem_comap, mem_torusAnnihilator_iff]
  exact ⟨fun hx χ hχ ↦ (torusCharacterPairing_quotient_eq_zero_iff r χ x).mpr
      (hx (intCastHom r χ) ⟨χ, hχ, rfl⟩),
    fun hx _ ⟨χ, hχ, hEq⟩ ↦ hEq ▸ (torusCharacterPairing_quotient_eq_zero_iff r χ x).mp (hx χ hχ)⟩

private theorem dotPairing_flip_eq (r : ℕ) :
    (ConeSubgroup.dotPairing r).flip = ConeSubgroup.dotPairing r := by
  ext x y; simp [ConeSubgroup.dotPairing_apply, mul_comm]

/-- **Pontryagin character-lattice duality for closed subgroups of `T^r`**:
The annihilator maps `K ↦ K^⊥` and `L ↦ L^⊥` establish an order-reversing bijection between
closed subgroups of `T^r = (ℝ / ℤ)^r` and subgroups of the character lattice `X^*(T^r) = ℤ^r`. -/
theorem torusSubgroup_characterLattice_duality (r : ℕ) :
    (∀ K : ClosedTorusSubgroup r,
      torusAnnihilator r (characterAnnihilator r K.subgroup) = K.subgroup) ∧
    (∀ L : AddSubgroup (CharacterLattice r),
      characterAnnihilator r (torusAnnihilator r L) = L) ∧
    (∀ K₁ K₂ : ClosedTorusSubgroup r,
      K₁ ≤ K₂ ↔ characterAnnihilator r K₂.subgroup ≤ characterAnnihilator r K₁.subgroup) := by
  have h1 : ∀ K : ClosedTorusSubgroup r,
      torusAnnihilator r (characterAnnihilator r K.subgroup) = K.subgroup := by
    intro K
    have hKclosed : IsClosed ((K.subgroup.comap (torusQuotientHom r)) : Set (Fin r → ℝ)) :=
      K.isClosed.preimage (continuous_torusQuotientHom r)
    have hdual : ConeSubgroup.intDual (ConeSubgroup.dotPairing r).flip
        (ConeSubgroup.intDual (ConeSubgroup.dotPairing r)
          (K.subgroup.comap (torusQuotientHom r))) =
        K.subgroup.comap (torusQuotientHom r) :=
      (ConeSubgroup.intDual_flip_intDual_eq_iff_isClosed
        (ConeSubgroup.continuousPerfectPairing_dotPairing r) _).mpr hKclosed
    rw [dotPairing_flip_eq, intDual_comap_eq_map_characterAnnihilator,
      intDual_map_eq_comap_torusAnnihilator] at hdual
    ext t; obtain ⟨x, rfl⟩ := surjective_torusQuotientHom r t
    simpa [AddSubgroup.mem_comap] using SetLike.ext_iff.mp hdual x
  have h2 : ∀ L : AddSubgroup (CharacterLattice r),
      characterAnnihilator r (torusAnnihilator r L) = L := by
    intro L
    have hdual := (ConeSubgroup.intDual_flip_intDual_eq_iff_isClosed
      (ConeSubgroup.continuousPerfectPairing_dotPairing r) _).mpr (isClosed_intCastHom_map r L)
    rw [dotPairing_flip_eq, intDual_map_eq_comap_torusAnnihilator,
      intDual_comap_eq_map_characterAnnihilator] at hdual
    ext χ; have hmem := SetLike.ext_iff.mp hdual (intCastHom r χ)
    simp only [AddSubgroup.mem_map] at hmem
    exact ⟨fun hχ ↦ let ⟨_, h', heq⟩ := hmem.mp ⟨χ, hχ, rfl⟩; injective_intCastHom r heq ▸ h',
      fun hχ ↦ let ⟨_, h', heq⟩ := hmem.mpr ⟨χ, hχ, rfl⟩; injective_intCastHom r heq ▸ h'⟩
  refine ⟨h1, h2, fun K₁ K₂ ↦ ⟨fun hle ↦ characterAnnihilator_anti hle, fun hle ↦ ?_⟩⟩
  change K₁.subgroup ≤ K₂.subgroup; rw [← h1 K₁, ← h1 K₂]; exact torusAnnihilator_anti hle

/-- The Pontryagin duality order isomorphism
`𝒮(T^r) ≃o (AddSubgroup (X^*(T^r)))ᵒᵈ`. -/
def torusSubgroupCharacterOrderIso (r : ℕ) :
    ClosedTorusSubgroup r ≃o (AddSubgroup (CharacterLattice r))ᵒᵈ where
  toFun K := OrderDual.toDual (characterAnnihilator r K.subgroup)
  invFun L := ClosedTorusSubgroup.ofCharacterSubgroup r (OrderDual.ofDual L)
  left_inv K := ClosedTorusSubgroup.ext ((torusSubgroup_characterLattice_duality r).1 K)
  right_inv L := OrderDual.ofDual.injective
    ((torusSubgroup_characterLattice_duality r).2.1 (OrderDual.ofDual L))
  map_rel_iff' := fun {K₁ K₂} ↦ ((torusSubgroup_characterLattice_duality r).2.2 K₁ K₂).symm

@[simp]
theorem torusSubgroupCharacterOrderIso_apply (r : ℕ) (K : ClosedTorusSubgroup r) :
    OrderDual.ofDual (torusSubgroupCharacterOrderIso r K) =
      characterAnnihilator r K.subgroup := by rfl

@[simp]
theorem torusSubgroupCharacterOrderIso_symm_apply (r : ℕ)
    (L : AddSubgroup (CharacterLattice r)) :
    (torusSubgroupCharacterOrderIso r).symm (OrderDual.toDual L) =
      ClosedTorusSubgroup.ofCharacterSubgroup r L := by rfl

@[simp]
theorem torusAnnihilator_top (r : ℕ) : torusAnnihilator r ⊤ = ⊥ := by
  simpa using (torusSubgroup_characterLattice_duality r).1 ⊥

@[simp]
theorem characterAnnihilator_top (r : ℕ) : characterAnnihilator r ⊤ = ⊥ := by
  simpa using (torusSubgroup_characterLattice_duality r).2.1 ⊥

/-- The character annihilator of a join `K₁ ⊔ K₂` is the meet `K₁^⊥ ⊓ K₂^⊥`. -/
@[simp]
theorem ClosedTorusSubgroup.characterAnnihilator_sup {r : ℕ}
    (K₁ K₂ : ClosedTorusSubgroup r) :
    characterAnnihilator r (K₁ ⊔ K₂).subgroup =
      characterAnnihilator r K₁.subgroup ⊓ characterAnnihilator r K₂.subgroup := by
  refine le_antisymm
    (le_inf (characterAnnihilator_anti (show K₁ ≤ K₁ ⊔ K₂ from le_sup_left))
      (characterAnnihilator_anti (show K₂ ≤ K₁ ⊔ K₂ from le_sup_right))) ?_
  rw [le_characterAnnihilator_iff]
  change K₁ ⊔ K₂ ≤ ClosedTorusSubgroup.ofCharacterSubgroup r _
  exact sup_le
    ((torusSubgroup_characterLattice_duality r).2.2 K₁ _ |>.mpr (by
      simp [(torusSubgroup_characterLattice_duality r).2.1]))
    ((torusSubgroup_characterLattice_duality r).2.2 K₂ _ |>.mpr (by
      simp [(torusSubgroup_characterLattice_duality r).2.1]))

/-! ### Lattice Saturation, Identity Component `K⁰`, Component Group, and Dimension -/

/-- The saturation `L^{sat} = {χ ∈ X^*(T^r) | ∃ n > 0, n • χ ∈ L}` of a character sublattice. -/
def latticeSaturation (r : ℕ) (L : AddSubgroup (CharacterLattice r)) :
    AddSubgroup (CharacterLattice r) where
  carrier := { χ : CharacterLattice r | ∃ n : ℕ, 0 < n ∧ (n : ℤ) • χ ∈ L }
  zero_mem' := ⟨1, Nat.one_pos, by simp⟩
  add_mem' := by
    rintro χ₁ χ₂ ⟨n₁, hn₁, h₁⟩ ⟨n₂, hn₂, h₂⟩
    refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, ?_⟩
    have heq : ((n₁ * n₂ : ℕ) : ℤ) • (χ₁ + χ₂) =
        (n₂ : ℤ) • ((n₁ : ℤ) • χ₁) + (n₁ : ℤ) • ((n₂ : ℤ) • χ₂) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [heq]; exact L.add_mem (L.zsmul_mem h₁ _) (L.zsmul_mem h₂ _)
  neg_mem' := by rintro χ ⟨n, hn, h⟩; exact ⟨n, hn, by simpa using L.neg_mem h⟩

theorem mem_latticeSaturation_iff {r : ℕ} {L : AddSubgroup (CharacterLattice r)}
    {χ : CharacterLattice r} :
    χ ∈ latticeSaturation r L ↔ ∃ n : ℕ, 0 < n ∧ (n : ℤ) • χ ∈ L := by rfl

theorem le_latticeSaturation (r : ℕ) (L : AddSubgroup (CharacterLattice r)) :
    L ≤ latticeSaturation r L := fun _ hχ ↦ ⟨1, Nat.one_pos, by simpa using hχ⟩

theorem latticeSaturation_mono {r : ℕ} {L₁ L₂ : AddSubgroup (CharacterLattice r)} (h : L₁ ≤ L₂) :
    latticeSaturation r L₁ ≤ latticeSaturation r L₂ :=
  fun _ ⟨n, hn, hmem⟩ ↦ ⟨n, hn, h hmem⟩

@[simp]
theorem latticeSaturation_idem (r : ℕ) (L : AddSubgroup (CharacterLattice r)) :
    latticeSaturation r (latticeSaturation r L) = latticeSaturation r L := by
  refine le_antisymm ?_ (le_latticeSaturation r _)
  rintro χ ⟨n, hn, ⟨m, hm, hmem⟩⟩
  refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  have heq : ((m * n : ℕ) : ℤ) • χ = (m : ℤ) • ((n : ℤ) • χ) := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rwa [heq]

@[simp]
theorem latticeSaturation_inf (r : ℕ) (L₁ L₂ : AddSubgroup (CharacterLattice r)) :
    latticeSaturation r (L₁ ⊓ L₂) = latticeSaturation r L₁ ⊓ latticeSaturation r L₂ := by
  refine le_antisymm
    (le_inf (latticeSaturation_mono inf_le_left) (latticeSaturation_mono inf_le_right)) ?_
  rintro χ ⟨⟨n₁, hn₁, h₁⟩, ⟨n₂, hn₂, h₂⟩⟩
  refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, ?_, ?_⟩
  · have : ((n₁ * n₂ : ℕ) : ℤ) • χ = (n₂ : ℤ) • ((n₁ : ℤ) • χ) := by
      ext i; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [this]; exact L₁.zsmul_mem h₁ _
  · have : ((n₁ * n₂ : ℕ) : ℤ) • χ = (n₁ : ℤ) • ((n₂ : ℤ) • χ) := by
      ext i; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [this]; exact L₂.zsmul_mem h₂ _

/-- A character sublattice `L ≤ X^*(T^r)` is saturated (cotorsion-free) if `L^{sat} = L`. -/
def IsSaturatedLattice (r : ℕ) (L : AddSubgroup (CharacterLattice r)) : Prop :=
  latticeSaturation r L = L

theorem isSaturatedLattice_def (r : ℕ) (L : AddSubgroup (CharacterLattice r)) :
    IsSaturatedLattice r L = (latticeSaturation r L = L) := by rfl

theorem isSaturatedLattice_iff {r : ℕ} {L : AddSubgroup (CharacterLattice r)} :
    IsSaturatedLattice r L ↔ ∀ (χ : CharacterLattice r) (n : ℕ),
      0 < n → (n : ℤ) • χ ∈ L → χ ∈ L :=
  ⟨fun h _ n hn hmem ↦ h ▸ ⟨n, hn, hmem⟩,
   fun h ↦ le_antisymm (fun χ ⟨n, hn, hmem⟩ ↦ h χ n hn hmem) (le_latticeSaturation r L)⟩

theorem isSaturatedLattice_latticeSaturation (r : ℕ) (L : AddSubgroup (CharacterLattice r)) :
    IsSaturatedLattice r (latticeSaturation r L) := latticeSaturation_idem r L

theorem isSaturatedLattice_iff_quotient_torsionFree {r : ℕ}
    {L : AddSubgroup (CharacterLattice r)} :
    IsSaturatedLattice r L ↔
      ∀ (x : CharacterLattice r ⧸ L) (n : ℕ), 0 < n → (n : ℤ) • x = 0 → x = 0 := by
  rw [isSaturatedLattice_iff]
  constructor
  · intro hsat x n hn hx
    induction x using QuotientAddGroup.induction_on with
    | H χ =>
      have hmem : (n : ℤ) • χ ∈ L := by
        rw [← QuotientAddGroup.eq_zero_iff]; simpa [QuotientAddGroup.mk_zsmul] using hx
      rw [QuotientAddGroup.eq_zero_iff]; exact hsat χ n hn hmem
  · intro htf χ n hn hmem
    have hq : (n : ℤ) • (QuotientAddGroup.mk χ : CharacterLattice r ⧸ L) = 0 := by
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]; exact hmem
    have h0 := htf _ n hn hq
    rwa [QuotientAddGroup.eq_zero_iff] at h0

/-- The identity component `K⁰` of a closed subgroup `K ≤ T^r`, defined via Pontryagin duality
as the annihilator of the saturation `(K^⊥)^{sat}`. -/
def ClosedTorusSubgroup.identityComponent {r : ℕ} (K : ClosedTorusSubgroup r) :
    ClosedTorusSubgroup r :=
  ClosedTorusSubgroup.ofCharacterSubgroup r
    (latticeSaturation r (characterAnnihilator r K.subgroup))

theorem ClosedTorusSubgroup.identityComponent_le {r : ℕ} (K : ClosedTorusSubgroup r) :
    K.identityComponent ≤ K := by
  rw [(torusSubgroup_characterLattice_duality r).2.2]
  simp only [identityComponent, ofCharacterSubgroup_subgroup,
    (torusSubgroup_characterLattice_duality r).2.1]
  exact le_latticeSaturation r _

@[simp]
theorem ClosedTorusSubgroup.characterAnnihilator_identityComponent {r : ℕ}
    (K : ClosedTorusSubgroup r) :
    characterAnnihilator r K.identityComponent.subgroup =
      latticeSaturation r (characterAnnihilator r K.subgroup) :=
  (torusSubgroup_characterLattice_duality r).2.1 _

@[simp]
theorem ClosedTorusSubgroup.identityComponent_idem {r : ℕ} (K : ClosedTorusSubgroup r) :
    K.identityComponent.identityComponent = K.identityComponent := by
  apply (torusSubgroupCharacterOrderIso r).injective; apply OrderDual.ofDual.injective; simp

theorem ClosedTorusSubgroup.identityComponent_mono {r : ℕ}
    {K₁ K₂ : ClosedTorusSubgroup r} (h : K₁ ≤ K₂) :
    K₁.identityComponent ≤ K₂.identityComponent := by
  rw [(torusSubgroup_characterLattice_duality r).2.2]
  simp only [characterAnnihilator_identityComponent]
  exact latticeSaturation_mono (characterAnnihilator_anti h)

/-- Taking identity components commutes with binary joins: `(K₁ ⊔ K₂)⁰ = K₁⁰ ⊔ K₂⁰`. -/
@[simp]
theorem ClosedTorusSubgroup.identityComponent_sup {r : ℕ}
    (K₁ K₂ : ClosedTorusSubgroup r) :
    (K₁ ⊔ K₂).identityComponent = K₁.identityComponent ⊔ K₂.identityComponent := by
  apply (torusSubgroupCharacterOrderIso r).injective; apply OrderDual.ofDual.injective
  simp [latticeSaturation_inf]

/-- A closed subgroup `K ≤ T^r` is connected (`K⁰ = K`, equivalently `K^⊥` is saturated; proved
below to be equivalent to `ConnectedSpace K.subgroup`). -/
def ClosedTorusSubgroup.IsConnected {r : ℕ} (K : ClosedTorusSubgroup r) : Prop :=
  K.identityComponent = K

theorem ClosedTorusSubgroup.isConnected_def {r : ℕ} (K : ClosedTorusSubgroup r) :
    K.IsConnected = (K.identityComponent = K) := by rfl

theorem ClosedTorusSubgroup.isConnected_iff_isSaturated {r : ℕ} (K : ClosedTorusSubgroup r) :
    K.IsConnected ↔ IsSaturatedLattice r (characterAnnihilator r K.subgroup) := by
  rw [isConnected_def, isSaturatedLattice_def]
  exact ⟨fun h ↦ by simpa using congrArg (fun M : ClosedTorusSubgroup r ↦
      characterAnnihilator r M.subgroup) h,
    fun h ↦ (torusSubgroupCharacterOrderIso r).injective (OrderDual.ofDual.injective (by simpa))⟩

theorem ClosedTorusSubgroup.isConnected_identityComponent {r : ℕ} (K : ClosedTorusSubgroup r) :
    K.identityComponent.IsConnected := K.identityComponent_idem

theorem ClosedTorusSubgroup.isConnected_bot (r : ℕ) : (⊥ : ClosedTorusSubgroup r).IsConnected := by
  rw [isConnected_iff_isSaturated, bot_subgroup, characterAnnihilator_bot, isSaturatedLattice_iff]
  intro _ _ _ _; trivial

theorem ClosedTorusSubgroup.isConnected_top (r : ℕ) : (⊤ : ClosedTorusSubgroup r).IsConnected := by
  rw [isConnected_iff_isSaturated, top_subgroup, characterAnnihilator_top, isSaturatedLattice_iff]
  intro χ n hn hmem; rw [AddSubgroup.mem_bot] at hmem ⊢; ext i
  have hi := congr_fun hmem i
  simp only [Pi.smul_apply, Pi.zero_apply, zsmul_eq_mul, mul_eq_zero] at hi
  exact hi.resolve_left (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn))

/-- Pontryagin dual of the component group `K / K⁰`, realized canonically as the quotient
`(K^⊥)^{sat} / K^⊥`. -/
abbrev ClosedTorusSubgroup.componentGroupDual {r : ℕ} (K : ClosedTorusSubgroup r) : Type :=
  ↥(latticeSaturation r (characterAnnihilator r K.subgroup)) ⧸
    (characterAnnihilator r K.subgroup).addSubgroupOf
      (latticeSaturation r (characterAnnihilator r K.subgroup))

/-- For every closed subgroup `K ≤ T^r`, the component-group dual `(K^⊥)^{sat} / K^⊥` is finite. -/
theorem ClosedTorusSubgroup.finite_componentGroupDual {r : ℕ} (K : ClosedTorusSubgroup r) :
    Finite K.componentGroupDual := by
  classical
  let L := characterAnnihilator r K.subgroup
  let Lsat := latticeSaturation r L
  let Q := ↥Lsat ⧸ L.addSubgroupOf Lsat
  change Finite Q
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian Lsat.toIntSubmodule
  have hSmem : ∀ s ∈ S, s ∈ Lsat := fun s hs ↦ show s ∈ Lsat.toIntSubmodule from
    hS ▸ Submodule.subset_span hs
  choose nfun hnfun hmemfun using fun s (hs : s ∈ S) ↦ mem_latticeSaturation_iff.mp (hSmem s hs)
  let N : ℕ := ∏ s ∈ S.attach, nfun s.1 s.2
  have hNpos : 0 < N := Finset.prod_pos fun s _ ↦ hnfun s.1 s.2
  have hNkill : ∀ x : Lsat, (N : ℤ) • x.1 ∈ L := fun x ↦ by
    have hx : x.1 ∈ Submodule.span ℤ (S : Set (CharacterLattice r)) := by
      have hx' : x.1 ∈ Lsat.toIntSubmodule := x.2; rwa [← hS] at hx'
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [smul_add]; exact L.add_mem ha hb)
      (fun c _ _ ha ↦ by rw [smul_comm]; exact L.zsmul_mem ha c) hx
    intro s hs
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun t : {a // a ∈ S} ↦ nfun t.1 t.2)
      (Finset.mem_attach S ⟨s, hs⟩)
    have heq : (N : ℤ) • s = (k : ℤ) • ((nfun s hs : ℤ) • s) := by
      change ((∏ t ∈ S.attach, nfun t.1 t.2 : ℕ) : ℤ) • s = _
      rw [hk]; ext i; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [heq]; exact L.zsmul_mem (hmemfun s hs) _
  have hNmod : ∀ q : Q, (N : ℤ) • q = 0 := fun q ↦ by
    induction q using QuotientAddGroup.induction_on with
    | H x => rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]; exact hNkill x
  have : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  let f : (S → ZMod N) → Q := fun c ↦
    ∑ s : S, (ZMod.val (c s) : ℤ) • (QuotientAddGroup.mk ⟨s.1, hSmem s.1 s.2⟩ : Q)
  refine Finite.of_surjective f fun q ↦ ?_
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    have hx : x.1 ∈ Submodule.span ℤ (S : Set (CharacterLattice r)) := by
      have hx' : x.1 ∈ Lsat.toIntSubmodule := x.2; rwa [← hS] at hx'
    obtain ⟨g, _, hg_sum⟩ := Submodule.mem_span_finset.mp hx
    refine ⟨fun s ↦ (g s.1 : ZMod N), ?_⟩
    have hterm : ∀ s : S,
        (ZMod.val (g s.1 : ZMod N) : ℤ) • (QuotientAddGroup.mk ⟨s.1, hSmem s.1 s.2⟩ : Q) =
        (g s.1) • (QuotientAddGroup.mk ⟨s.1, hSmem s.1 s.2⟩ : Q) := fun s ↦ by
      have hmod : (ZMod.val (g s.1 : ZMod N) : ℤ) ≡ g s.1 [ZMOD (N : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]; simp
      obtain ⟨k, hk⟩ := hmod.symm.dvd
      set qs : Q := QuotientAddGroup.mk ⟨s.1, hSmem s.1 s.2⟩
      rw [← sub_eq_zero, ← sub_smul, hk, mul_smul, smul_comm, hNmod qs, smul_zero]
    change ∑ s : S, _ = _; simp_rw [hterm]
    have hmk : (∑ s : S, (g s.1) • (QuotientAddGroup.mk ⟨s.1, hSmem s.1 s.2⟩ : Q)) =
        QuotientAddGroup.mk ⟨∑ s : S, g s.1 • s.1,
          Lsat.sum_mem fun s _ ↦ Lsat.zsmul_mem (hSmem s.1 s.2) _⟩ := by
      have h1 : ∀ s : S, (g s.1) • (QuotientAddGroup.mk ⟨s.1, hSmem s.1 s.2⟩ : Q) =
          QuotientAddGroup.mk' (L.addSubgroupOf Lsat)
            ⟨g s.1 • s.1, Lsat.zsmul_mem (hSmem s.1 s.2) _⟩ := fun s ↦ by
        change (g s.1) • (QuotientAddGroup.mk ⟨s.1, hSmem s.1 s.2⟩ : Q) =
          QuotientAddGroup.mk ((g s.1) • (⟨s.1, hSmem s.1 s.2⟩ : Lsat))
        rw [QuotientAddGroup.mk_zsmul]
      simp_rw [h1, ← map_sum (QuotientAddGroup.mk' (L.addSubgroupOf Lsat))]
      change QuotientAddGroup.mk _ = QuotientAddGroup.mk _; congr 1; apply Subtype.ext; simp
    rw [hmk]; congr 1; apply Subtype.ext
    change ∑ s : S, g s.1 • s.1 = x.1
    rw [← hg_sum, Finset.sum_coe_sort S (fun s ↦ g s • s)]

/-- Rationalized subspace of `ℚ^r` spanned by a character sublattice `L ≤ X^*(T^r)`. -/
def latticeRatSpan (r : ℕ) (L : AddSubgroup (CharacterLattice r)) : Submodule ℚ (Fin r → ℚ) :=
  Submodule.span ℚ ((fun χ : CharacterLattice r ↦ fun i : Fin r ↦ (χ i : ℚ)) ''
    (L : Set (CharacterLattice r)))

/-- The rank `rank(L) = dim_ℚ(L ⊗_ℤ ℚ)` of a character sublattice `L ≤ X^*(T^r)`. -/
noncomputable def latticeRank (r : ℕ) (L : AddSubgroup (CharacterLattice r)) : ℕ :=
  Module.finrank ℚ (latticeRatSpan r L)

theorem latticeRank_def (r : ℕ) (L : AddSubgroup (CharacterLattice r)) :
    latticeRank r L = Module.finrank ℚ (latticeRatSpan r L) := by rfl

theorem latticeRank_le (r : ℕ) (L : AddSubgroup (CharacterLattice r)) :
    latticeRank r L ≤ r := by
  simpa [latticeRank_def] using Submodule.finrank_le (latticeRatSpan r L)

theorem latticeRank_mono {r : ℕ} {L₁ L₂ : AddSubgroup (CharacterLattice r)} (h : L₁ ≤ L₂) :
    latticeRank r L₁ ≤ latticeRank r L₂ :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono h))

theorem latticeRatSpan_mono {r : ℕ} {L₁ L₂ : AddSubgroup (CharacterLattice r)} (h : L₁ ≤ L₂) :
    latticeRatSpan r L₁ ≤ latticeRatSpan r L₂ := Submodule.span_mono (Set.image_mono h)

theorem mem_latticeRatSpan_of_mem {r : ℕ} {L : AddSubgroup (CharacterLattice r)}
    {χ : CharacterLattice r} (h : χ ∈ L) : (fun i : Fin r ↦ (χ i : ℚ)) ∈ latticeRatSpan r L :=
  Submodule.subset_span ⟨χ, h, rfl⟩

@[simp]
theorem latticeRatSpan_latticeSaturation (r : ℕ) (L : AddSubgroup (CharacterLattice r)) :
    latticeRatSpan r (latticeSaturation r L) = latticeRatSpan r L := by
  refine le_antisymm ?_ (Submodule.span_mono (Set.image_mono (le_latticeSaturation r L)))
  rw [latticeRatSpan, Submodule.span_le]
  rintro _ ⟨χ, ⟨n, hn, hmem⟩, rfl⟩; dsimp only
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hvec : (fun i : Fin r ↦ (χ i : ℚ)) =
      (n : ℚ)⁻¹ • (fun i : Fin r ↦ (((n : ℤ) • χ) i : ℚ)) := by ext i; simp [hn0]
  rw [hvec]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(n : ℤ) • χ, hmem, rfl⟩)

@[simp]
theorem latticeRank_latticeSaturation (r : ℕ) (L : AddSubgroup (CharacterLattice r)) :
    latticeRank r (latticeSaturation r L) = latticeRank r L := by
  rw [latticeRank_def, latticeRank_def, latticeRatSpan_latticeSaturation]

@[simp]
theorem latticeRank_bot (r : ℕ) : latticeRank r ⊥ = 0 := by
  have h : latticeRatSpan r ⊥ = ⊥ := by
    rw [latticeRatSpan, eq_bot_iff, Submodule.span_le]
    rintro _ ⟨χ, hχ, rfl⟩; rw [SetLike.mem_coe, AddSubgroup.mem_bot] at hχ; subst hχ; simp; rfl
  rw [latticeRank_def, h, finrank_bot]

@[simp]
theorem latticeRank_top (r : ℕ) : latticeRank r ⊤ = r := by
  have h : latticeRatSpan r ⊤ = ⊤ := by
    rw [latticeRatSpan, eq_top_iff]; intro v _
    have hlin : v = ∑ i : Fin r,
        v i • (fun j : Fin r ↦ ((Pi.single i (1 : ℤ) : CharacterLattice r) j : ℚ)) := by
      ext j; simp [Pi.single_apply]
    rw [hlin]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Pi.single i 1, trivial, rfl⟩)
  rw [latticeRank_def, h, finrank_top, Module.finrank_pi, Fintype.card_fin]

/-- If `L₁ ≤ L₂` have equal rank and `L₁` is saturated, then `L₁ = L₂`. -/
theorem eq_of_le_of_latticeRank_eq_of_isSaturated {r : ℕ}
    {L₁ L₂ : AddSubgroup (CharacterLattice r)}
    (hle : L₁ ≤ L₂) (hrk : latticeRank r L₁ = latticeRank r L₂)
    (hsat : IsSaturatedLattice r L₁) : L₁ = L₂ := by
  have hspan : latticeRatSpan r L₁ = latticeRatSpan r L₂ :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (Set.image_mono hle)) hrk
  refine le_antisymm hle fun χ hχ ↦ ?_
  have hmem : (fun i : Fin r ↦ (χ i : ℚ)) ∈ latticeRatSpan r L₁ :=
    hspan ▸ Submodule.subset_span ⟨χ, hχ, rfl⟩
  rw [latticeRatSpan, Finsupp.mem_span_image_iff_linearCombination] at hmem
  obtain ⟨c, hc_supp, hc_eq⟩ := hmem
  let d : ℕ := ∏ ψ ∈ c.support, (c ψ).den
  have hd_pos : 0 < d := Finset.prod_pos fun ψ _ ↦ (c ψ).pos
  have hd_mem : (d : ℤ) • χ ∈ L₁ := by
    have hsum : (d : ℤ) • χ =
        ∑ ψ ∈ c.support, ((d : ℤ) * (c ψ).num / ((c ψ).den : ℤ)) • ψ := by
      ext i; have hqi := congr_fun hc_eq i
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hqi
      refine Int.cast_injective (α := ℚ) ?_
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, Finset.sum_apply,
        Int.cast_sum]
      rw [← hqi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ hψ ↦ ?_
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun a ↦ (c a).den) hψ
      have hden0 : ((c ψ).den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt (c ψ).pos)
      have hdiv : (d : ℤ) * (c ψ).num / ((c ψ).den : ℤ) = (k : ℤ) * (c ψ).num := by
        change ((∏ a ∈ c.support, (c a).den : ℕ) : ℤ) * (c ψ).num / ((c ψ).den : ℤ) = _
        rw [hk, Nat.cast_mul, mul_assoc, Int.mul_ediv_cancel_left _ hden0]
      have hdq : (d : ℚ) = ((c ψ).den : ℚ) * (k : ℚ) := by
        change ((∏ a ∈ c.support, (c a).den : ℕ) : ℚ) = _; rw [hk, Nat.cast_mul]
      rw [hdiv, hdq, Int.cast_mul, Int.cast_natCast]
      calc ((c ψ).den : ℚ) * (k : ℚ) * (c ψ * (ψ i : ℚ))
          = (k : ℚ) * (c ψ * ((c ψ).den : ℚ)) * (ψ i : ℚ) := by ring
        _ = (k : ℚ) * ((c ψ).num : ℚ) * (ψ i : ℚ) := by rw [Rat.mul_den_eq_num]
    rw [hsum]; exact L₁.sum_mem fun ψ hψ ↦ L₁.zsmul_mem (hc_supp hψ) _
  exact (isSaturatedLattice_iff.mp hsat) χ d hd_pos hd_mem

/-- The codimension `codim(K) = rank(K^⊥)` of a closed subgroup `K ≤ T^r`. -/
noncomputable def ClosedTorusSubgroup.codim {r : ℕ} (K : ClosedTorusSubgroup r) : ℕ :=
  latticeRank r (characterAnnihilator r K.subgroup)

/-- The dimension `dim(K) = r - codim(K)` of a closed subgroup `K ≤ T^r`. -/
noncomputable def ClosedTorusSubgroup.dim {r : ℕ} (K : ClosedTorusSubgroup r) : ℕ :=
  r - K.codim

theorem ClosedTorusSubgroup.codim_def {r : ℕ} (K : ClosedTorusSubgroup r) :
    K.codim = latticeRank r (characterAnnihilator r K.subgroup) := by rfl

theorem ClosedTorusSubgroup.dim_def {r : ℕ} (K : ClosedTorusSubgroup r) :
    K.dim = r - K.codim := by rfl

theorem ClosedTorusSubgroup.codim_le {r : ℕ} (K : ClosedTorusSubgroup r) :
    K.codim ≤ r := latticeRank_le r _

theorem ClosedTorusSubgroup.dim_le {r : ℕ} (K : ClosedTorusSubgroup r) :
    K.dim ≤ r := Nat.sub_le r K.codim

theorem ClosedTorusSubgroup.dim_add_codim {r : ℕ} (K : ClosedTorusSubgroup r) :
    K.dim + K.codim = r := Nat.sub_add_cancel K.codim_le

@[simp] theorem ClosedTorusSubgroup.codim_identityComponent {r : ℕ} (K : ClosedTorusSubgroup r) :
    K.identityComponent.codim = K.codim := by simp [codim_def]

@[simp] theorem ClosedTorusSubgroup.dim_identityComponent {r : ℕ} (K : ClosedTorusSubgroup r) :
    K.identityComponent.dim = K.dim := by simp [dim_def]

theorem ClosedTorusSubgroup.codim_anti {r : ℕ} {K₁ K₂ : ClosedTorusSubgroup r} (h : K₁ ≤ K₂) :
    K₂.codim ≤ K₁.codim := latticeRank_mono (characterAnnihilator_anti h)

theorem ClosedTorusSubgroup.dim_mono {r : ℕ} {K₁ K₂ : ClosedTorusSubgroup r} (h : K₁ ≤ K₂) :
    K₁.dim ≤ K₂.dim := Nat.sub_le_sub_left (codim_anti h) r

@[simp] theorem ClosedTorusSubgroup.codim_bot (r : ℕ) : (⊥ : ClosedTorusSubgroup r).codim = r := by
  simp [codim_def]

@[simp] theorem ClosedTorusSubgroup.dim_bot (r : ℕ) : (⊥ : ClosedTorusSubgroup r).dim = 0 := by
  simp [dim_def]

@[simp] theorem ClosedTorusSubgroup.codim_top (r : ℕ) : (⊤ : ClosedTorusSubgroup r).codim = 0 := by
  simp [codim_def]

@[simp] theorem ClosedTorusSubgroup.dim_top (r : ℕ) : (⊤ : ClosedTorusSubgroup r).dim = r := by
  simp [dim_def]

/-- If `H₁ ≤ H₂` have the same dimension and `H₂` is connected, then `H₁ = H₂`. -/
theorem ClosedTorusSubgroup.eq_of_le_of_dim_eq {r : ℕ} {H₁ H₂ : ClosedTorusSubgroup r}
    (h₂ : H₂.IsConnected) (hle : H₁ ≤ H₂) (hdim : H₁.dim = H₂.dim) : H₁ = H₂ := by
  have hcodim : H₂.codim = H₁.codim := by
    have ha := H₁.dim_add_codim; have hb := H₂.dim_add_codim; omega
  have hEq := eq_of_le_of_latticeRank_eq_of_isSaturated
    (characterAnnihilator_anti hle) hcodim ((isConnected_iff_isSaturated H₂).mp h₂)
  exact (torusSubgroupCharacterOrderIso r).injective (OrderDual.ofDual.injective hEq.symm)

/-- A strict inclusion `H₁ < H₂` with `H₂` connected strictly increases dimension. -/
theorem ClosedTorusSubgroup.dim_lt_of_lt {r : ℕ} {H₁ H₂ : ClosedTorusSubgroup r}
    (h₂ : H₂.IsConnected) (hlt : H₁ < H₂) : H₁.dim < H₂.dim :=
  lt_of_le_of_ne (dim_mono hlt.le) fun heq ↦ hlt.ne (eq_of_le_of_dim_eq h₂ hlt.le heq)

/-- A closed subgroup `K ≤ T^r` has dimension `0` iff its identity component is trivial
(`K⁰ = ⊥`). -/
theorem ClosedTorusSubgroup.dim_eq_zero_iff_identityComponent_eq_bot {r : ℕ}
    (K : ClosedTorusSubgroup r) : K.dim = 0 ↔ K.identityComponent = ⊥ :=
  ⟨fun hdim ↦ (eq_of_le_of_dim_eq K.isConnected_identityComponent bot_le (by simp [hdim])).symm,
   fun hbot ↦ by rw [← K.dim_identityComponent, hbot, dim_bot]⟩

/-- Every closed subgroup `K ≤ T^r` of dimension `0` is finite. -/
theorem ClosedTorusSubgroup.finite_of_dim_eq_zero {r : ℕ}
    {K : ClosedTorusSubgroup r} (hdim : K.dim = 0) : Finite K.subgroup := by
  have htop : latticeSaturation r (characterAnnihilator r K.subgroup) = ⊤ := by
    have hbot := (K.dim_eq_zero_iff_identityComponent_eq_bot).mp hdim
    simpa using congrArg (fun M : ClosedTorusSubgroup r ↦ characterAnnihilator r M.subgroup) hbot
  have hcodim : ∀ i : Fin r, ∃ n : ℕ, 0 < n ∧
      (n : ℤ) • (Pi.single i (1 : ℤ) : CharacterLattice r) ∈
        characterAnnihilator r K.subgroup := fun i ↦ mem_latticeSaturation_iff.mp (htop ▸ trivial)
  choose nfun hnfun hmemfun using hcodim
  let N : ℕ := ∏ i : Fin r, nfun i
  have hNpos : 0 < N := Finset.prod_pos fun i _ ↦ hnfun i
  have hNkill : ∀ t ∈ K.subgroup, ∀ i : Fin r, (N : ℤ) • t i = 0 := fun t ht i ↦ by
    have hi := (mem_characterAnnihilator_iff.mp (hmemfun i)) t ht
    rw [torusCharacterPairing_def] at hi
    have hsingle : (∑ j : Fin r, ((nfun i : ℤ) •
        (Pi.single i (1 : ℤ) : CharacterLattice r)) j • t j) = (nfun i : ℤ) • t i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    rw [hsingle] at hi
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem nfun (Finset.mem_univ i)
    change ((∏ j : Fin r, nfun j : ℕ) : ℤ) • t i = 0
    rw [hk, Nat.cast_mul, mul_zsmul, zsmul_comm, hi, smul_zero]
  have : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  let φ : (Fin r → ZMod N) → CompactTorus r := fun c i ↦ ZMod.toAddCircle (c i)
  have hsub : (K.subgroup : Set (CompactTorus r)) ⊆ Set.range φ := fun t ht ↦ by
    have hcoord : ∀ i : Fin r, ∃ c : ZMod N, ZMod.toAddCircle c = t i := fun i ↦ by
      obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (t i)
      have h0 : (N : ℤ) • (QuotientAddGroup.mk x : UnitAddCircle) = 0 := hx ▸ hNkill t ht i
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_zmultiples_iff] at h0
      obtain ⟨m, hm⟩ := h0
      refine ⟨(m : ZMod N), ?_⟩
      rw [ZMod.toAddCircle_intCast, ← hx]; congr 1
      have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNpos)
      have hm' : (m : ℝ) = (N : ℝ) * x := by simpa [zsmul_eq_mul] using hm
      field_simp [hNr]; linarith
    choose c hc using hcoord; exact ⟨c, funext hc⟩
  exact ((Set.finite_range φ).subset hsub).to_subtype

/-- Conversely, every finite closed subgroup `K ≤ T^r` has dimension `0`. -/
theorem ClosedTorusSubgroup.dim_eq_zero_of_finite {r : ℕ}
    {K : ClosedTorusSubgroup r} (hfin : Finite K.subgroup) : K.dim = 0 := by
  have : Fintype K.subgroup := Fintype.ofFinite K.subgroup
  let N : ℕ := Fintype.card K.subgroup
  have hNpos : 0 < N := Fintype.card_pos_iff.mpr ⟨⟨0, K.subgroup.zero_mem⟩⟩
  have hsat : latticeSaturation r (characterAnnihilator r K.subgroup) = ⊤ := by
    rw [eq_top_iff]; intro χ _
    refine ⟨N, hNpos, ?_⟩; rw [mem_characterAnnihilator_iff]; intro t ht
    rw [torusCharacterPairing_zsmul_left, ← torusCharacterPairing_zsmul_right]
    have ht0 : (N : ℤ) • t = 0 := by
      have hord : N • (⟨t, ht⟩ : K.subgroup) = 0 :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_card (x := (⟨t, ht⟩ : K.subgroup)))
      simpa [← natCast_zsmul] using congrArg Subtype.val hord
    rw [ht0, torusCharacterPairing_zero_right]
  rw [dim_def, codim_def, ← latticeRank_latticeSaturation, hsat, latticeRank_top, Nat.sub_self]

/-- Dimension-zero characterization of finite closed subgroups of `T^r`. -/
theorem ClosedTorusSubgroup.finite_iff_dim_eq_zero {r : ℕ} (K : ClosedTorusSubgroup r) :
    Finite K.subgroup ↔ K.dim = 0 :=
  ⟨dim_eq_zero_of_finite, finite_of_dim_eq_zero⟩

/-- A closed subgroup `K ≤ T^r` is algebraically connected (`K⁰ = K`) if and only if its
underlying topological space `K.subgroup` is connected. -/
theorem ClosedTorusSubgroup.isConnected_iff_connectedSpace {r : ℕ} (K : ClosedTorusSubgroup r) :
    K.IsConnected ↔ ConnectedSpace K.subgroup := by
  classical
  constructor
  · intro hconn
    have hsat := (isConnected_iff_isSaturated K).mp hconn
    let Lsub := (characterAnnihilator r K.subgroup).toIntSubmodule
    let Q := CharacterLattice r ⧸ Lsub
    have : Module.IsTorsionFree ℤ Q := by
      rw [Module.isTorsionFree_iff_smul_eq_zero]; intro a x hax
      by_cases ha : a = 0
      · exact Or.inl ha
      · right
        have hnat : ((a.natAbs : ℕ) : ℤ) • x = 0 := by
          rcases Int.natAbs_eq a with h | h
          · rwa [← h]
          · rw [← neg_eq_zero, ← neg_zsmul, ← h]; exact hax
        exact (isSaturatedLattice_iff_quotient_torsionFree.mp hsat) x a.natAbs
          (Int.natAbs_pos.mpr ha) hnat
    have : Module.Finite ℤ Q := Module.Finite.of_surjective Lsub.mkQ (Submodule.mkQ_surjective _)
    have : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
    let bQ := Module.Free.chooseBasis ℤ Q
    let ι := Module.Free.ChooseBasisIndex ℤ Q
    have : Fintype ι := Fintype.ofFinite ι
    let ψ : (ι → UnitAddCircle) → CompactTorus r := fun u j ↦
      ∑ k : ι, (bQ.repr (Lsub.mkQ (Pi.single j (1 : ℤ))) k) • u k
    have hψ_cont : Continuous ψ := by unfold ψ; fun_prop
    have hψ_mem : ∀ u : ι → UnitAddCircle, ψ u ∈ K.subgroup := fun u ↦ by
      rw [← (torusSubgroup_characterLattice_duality r).1 K, mem_torusAnnihilator_iff]
      intro χ hχ; rw [torusCharacterPairing_def]
      have hcomm : ∑ j : Fin r, χ j • ψ u j = ∑ k : ι, (bQ.repr (Lsub.mkQ χ) k) • u k := by
        simp only [ψ, Finset.smul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hcoeff : ∑ j : Fin r, χ j * bQ.repr (Lsub.mkQ (Pi.single j (1 : ℤ))) k =
            bQ.repr (Lsub.mkQ χ) k := by
          have hχ_eq : χ = ∑ j : Fin r, χ j • (Pi.single j (1 : ℤ) : CharacterLattice r) := by
            ext m; simp [Finset.sum_apply, Pi.single_apply]
          have hlin := congrArg (Finsupp.lapply (R := ℤ) k)
            (show bQ.repr (Lsub.mkQ χ) =
                ∑ j : Fin r, χ j • bQ.repr (Lsub.mkQ (Pi.single j (1 : ℤ))) by
              conv_lhs => rw [hχ_eq, map_sum, map_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [map_zsmul, map_zsmul])
          rw [map_sum] at hlin; simpa [Finsupp.lapply_apply, smul_eq_mul] using hlin.symm
        rw [← hcoeff]; symm; rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun j _ ↦ mul_zsmul ..
      rw [hcomm]
      have hmk0 : Lsub.mkQ χ = 0 := (Submodule.Quotient.mk_eq_zero Lsub).mpr hχ
      simp [hmk0]
    let φ : (ι → UnitAddCircle) → K.subgroup := fun u ↦ ⟨ψ u, hψ_mem u⟩
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨t, ht⟩
      let pairHom : CharacterLattice r →+ UnitAddCircle :=
        { toFun := fun χ ↦ torusCharacterPairing r χ t
          map_zero' := torusCharacterPairing_zero_left r t
          map_add' := fun χ₁ χ₂ ↦ torusCharacterPairing_add_left r χ₁ χ₂ t }
      let desc : Q →+ UnitAddCircle := QuotientAddGroup.lift _ pairHom
        (fun χ hχ ↦ (mem_characterAnnihilator_iff.mp hχ) t ht)
      refine ⟨fun k ↦ desc (bQ k), Subtype.ext ?_⟩
      ext j
      change ∑ k : ι, (bQ.repr (Lsub.mkQ (Pi.single j (1 : ℤ))) k) • desc (bQ k) = t j
      have hsum : ∑ k : ι, (bQ.repr (Lsub.mkQ (Pi.single j (1 : ℤ))) k) • desc (bQ k) =
          desc (∑ k : ι, (bQ.repr (Lsub.mkQ (Pi.single j (1 : ℤ))) k) • bQ k) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ (map_zsmul desc _ _).symm
      rw [hsum, bQ.sum_repr]
      change pairHom (Pi.single j (1 : ℤ)) = t j
      simp [pairHom, torusCharacterPairing_def, Pi.single_apply]
    exact hφ_surj.connectedSpace (hψ_cont.subtype_mk hψ_mem)
  · intro hconn
    rw [isConnected_iff_isSaturated, isSaturatedLattice_iff]
    intro χ n hn hmem; rw [mem_characterAnnihilator_iff]; intro t ht
    let f : K.subgroup → UnitAddCircle := fun x ↦ torusCharacterPairing r χ x.1
    have hf_cont : Continuous f :=
      (continuous_torusCharacterPairing_right r χ).comp continuous_subtype_val
    have hfin : (Set.range f).Finite := by
      have : NeZero n := ⟨Nat.ne_of_gt hn⟩
      refine (Set.finite_range (ZMod.toAddCircle (N := n))).subset ?_
      rintro _ ⟨x, rfl⟩
      obtain ⟨r₀, hr₀⟩ := QuotientAddGroup.mk_surjective (f x)
      have h0 : (n : ℤ) • (QuotientAddGroup.mk r₀ : UnitAddCircle) = 0 := by
        rw [hr₀, show (n : ℤ) • f x = 0 from by
          rw [← torusCharacterPairing_zsmul_left]
          exact (mem_characterAnnihilator_iff.mp hmem) x.1 x.2]
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_zmultiples_iff] at h0
      obtain ⟨m, hm⟩ := h0
      refine ⟨(m : ZMod n), ?_⟩
      rw [ZMod.toAddCircle_intCast, ← hr₀]; congr 1
      have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
      have hm' : (m : ℝ) = (n : ℝ) * r₀ := by simpa [zsmul_eq_mul] using hm
      field_simp [hnr]; linarith
    have hpreconn : IsPreconnected (Set.range f) := by
      rw [← Set.image_univ]; exact isPreconnected_univ.image f hf_cont.continuousOn
    have : Finite (Set.range f) := hfin.to_subtype
    have : DiscreteTopology (Set.range f) := Finite.instDiscreteTopology (X := Set.range f)
    have hsub : (Set.range f).Subsingleton := fun a ha b hb ↦ by
      have : ConnectedSpace (Set.range f) :=
        _root_.isConnected_iff_connectedSpace.mp ⟨⟨f ⟨0, K.subgroup.zero_mem⟩, ⟨_, rfl⟩⟩, hpreconn⟩
      have hclopen : IsClopen ({(⟨a, ha⟩ : Set.range f)} : Set (Set.range f)) :=
        ⟨isClosed_discrete _, isOpen_discrete _⟩
      have huniv : ({(⟨a, ha⟩ : Set.range f)} : Set (Set.range f)) = Set.univ :=
        hclopen.eq_univ ⟨⟨a, ha⟩, rfl⟩
      have hb' : (⟨b, hb⟩ : Set.range f) ∈ ({(⟨a, ha⟩ : Set.range f)} : Set (Set.range f)) := by
        rw [huniv]; trivial
      exact (congrArg Subtype.val hb').symm
    simpa [f] using hsub ⟨⟨t, ht⟩, rfl⟩ ⟨⟨0, K.subgroup.zero_mem⟩, rfl⟩

/-! ### Isotropy Families, Dimension Filtration, and Adjacent Slice Isolation -/

/-- A downward-closed isotropy family `ℱ ⊆ 𝒮(T^r)` of closed subgroups of `T^r`. -/
@[ext]
structure IsotropyFamily (r : ℕ) where
  /-- The underlying set of closed subgroups belonging to the family. -/
  carrier : Set (ClosedTorusSubgroup r)
  /-- Downward closure under subgroup inclusion. -/
  down_closed : ∀ ⦃H K : ClosedTorusSubgroup r⦄, H ≤ K → K ∈ carrier → H ∈ carrier

instance instSetLikeIsotropyFamily (r : ℕ) :
    SetLike (IsotropyFamily r) (ClosedTorusSubgroup r) where
  coe F := F.carrier
  coe_injective _ _ h := IsotropyFamily.ext h

instance instPartialOrderIsotropyFamily (r : ℕ) : PartialOrder (IsotropyFamily r) :=
  PartialOrder.lift (fun F : IsotropyFamily r ↦ F.carrier) (fun _ _ h ↦ IsotropyFamily.ext h)

@[simp]
theorem IsotropyFamily.mem_iff {r : ℕ} {F : IsotropyFamily r} {K : ClosedTorusSubgroup r} :
    K ∈ F ↔ K ∈ F.carrier := by rfl

@[simp]
theorem IsotropyFamily.le_iff {r : ℕ} {F₁ F₂ : IsotropyFamily r} :
    F₁ ≤ F₂ ↔ F₁.carrier ⊆ F₂.carrier := by rfl

/-- Upward-closed cofamily predicate on sets of closed subgroups of `T^r`. -/
def IsUpwardClosedFamily (r : ℕ) (U : Set (ClosedTorusSubgroup r)) : Prop :=
  ∀ ⦃H K : ClosedTorusSubgroup r⦄, H ≤ K → H ∈ U → K ∈ U

theorem isUpwardClosedFamily_def (r : ℕ) (U : Set (ClosedTorusSubgroup r)) :
    IsUpwardClosedFamily r U =
      (∀ ⦃H K : ClosedTorusSubgroup r⦄, H ≤ K → H ∈ U → K ∈ U) := by rfl

theorem isUpwardClosedFamily_compl_isotropyFamily {r : ℕ} (F : IsotropyFamily r) :
    IsUpwardClosedFamily r F.carrierᶜ :=
  fun _ _ hle hH hK ↦ hH (F.down_closed hle hK)

/-- The dimension filtration `ℱ_{≤ d} = {K ∈ 𝒮(T^r) | dim(K) ≤ d}`. -/
def dimFiltration (r d : ℕ) : IsotropyFamily r where
  carrier := { K : ClosedTorusSubgroup r | K.dim ≤ d }
  down_closed _ _ hle hK := le_trans (ClosedTorusSubgroup.dim_mono hle) hK

theorem mem_dimFiltration_iff {r d : ℕ} {K : ClosedTorusSubgroup r} :
    K ∈ dimFiltration r d ↔ K.dim ≤ d := by rfl

theorem dimFiltration_mono (r : ℕ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    dimFiltration r d₁ ≤ dimFiltration r d₂ := fun _ hK ↦ le_trans hK h

theorem dimFiltration_zero_eq_finite (r : ℕ) :
    (dimFiltration r 0).carrier = { K : ClosedTorusSubgroup r | Finite K.subgroup } := by
  ext K; change K.dim ≤ 0 ↔ Finite K.subgroup
  rw [Nat.le_zero, ClosedTorusSubgroup.finite_iff_dim_eq_zero]

theorem dimFiltration_rank_eq_univ (r : ℕ) :
    (dimFiltration r r).carrier = Set.univ := by
  ext K; change K.dim ≤ r ↔ True; exact iff_true_intro K.dim_le

/-- Principal isotropy family `ℱ(≤ K)` generated by a closed subgroup `K ≤ T^r`. -/
def principalIsotropyFamily {r : ℕ} (K : ClosedTorusSubgroup r) : IsotropyFamily r where
  carrier := { H : ClosedTorusSubgroup r | H ≤ K }
  down_closed _ _ hle hM := le_trans hle hM

/-- Proper sub-family `ℱ(< K)` of strict closed subgroups of `K ≤ T^r`. -/
def strictSubgroupFamily {r : ℕ} (K : ClosedTorusSubgroup r) : IsotropyFamily r where
  carrier := { H : ClosedTorusSubgroup r | H < K }
  down_closed _ _ hle hM := lt_of_le_of_lt hle hM

theorem mem_principalIsotropyFamily_iff {r : ℕ} {H K : ClosedTorusSubgroup r} :
    H ∈ principalIsotropyFamily K ↔ H ≤ K := by rfl

theorem mem_strictSubgroupFamily_iff {r : ℕ} {H K : ClosedTorusSubgroup r} :
    H ∈ strictSubgroupFamily K ↔ H < K := by rfl

/-- An adjacent isotropy pair `ℱ' ⊂ ℱ` differing by the single closed subgroup `{K}`,
corresponding to an isotropy-slice cofiber `E(ℱ, ℱ')_+` supported exclusively at `K`. -/
def IsAdjacentIsotropyPair {r : ℕ} (F' F : IsotropyFamily r) (K : ClosedTorusSubgroup r) : Prop :=
  F' ≤ F ∧ F.carrier \ F'.carrier = {K}

theorem isAdjacentIsotropyPair_def {r : ℕ} (F' F : IsotropyFamily r) (K : ClosedTorusSubgroup r) :
    IsAdjacentIsotropyPair F' F K = (F' ≤ F ∧ F.carrier \ F'.carrier = {K}) := by rfl

/-- The geometric-slice fixed-point support of a pair of isotropy families `ℱ' ≤ ℱ`. -/
def geometricSliceSupport {r : ℕ} (F' F : IsotropyFamily r) : Set (ClosedTorusSubgroup r) :=
  F.carrier \ F'.carrier

@[simp]
theorem mem_geometricSliceSupport_iff {r : ℕ} {F' F : IsotropyFamily r}
    {H : ClosedTorusSubgroup r} :
    H ∈ geometricSliceSupport F' F ↔ H ∈ F ∧ H ∉ F' := by rfl

/-- **Geometric slice isolation for adjacent isotropy pairs**:
A pair `ℱ' ≤ ℱ` is adjacent at `K` if and only if `K ∈ ℱ`, `K ∉ ℱ'`, `ℱ = insert K ℱ'`,
every proper subgroup `H < K` lies in `ℱ'`, `K` is maximal in `ℱ`, and the geometric-slice
support `ℱ \ ℱ'` isolates `{K}` uniquely. -/
theorem adjacentIsotropyPair_geometricSlice_isolate {r : ℕ}
    (F' F : IsotropyFamily r) (K : ClosedTorusSubgroup r) :
    IsAdjacentIsotropyPair F' F K ↔
      (K ∈ F ∧ K ∉ F' ∧ F.carrier = insert K F'.carrier ∧
        (∀ H : ClosedTorusSubgroup r, H < K → H ∈ F') ∧
        (∀ L : ClosedTorusSubgroup r, L ∈ F → K ≤ L → L = K) ∧
        (∀ H : ClosedTorusSubgroup r, H ∈ geometricSliceSupport F' F ↔ H = K)) := by
  constructor
  · rintro ⟨hle, hdiff⟩
    have hKmem : K ∈ F.carrier \ F'.carrier := by rw [hdiff]; rfl
    refine ⟨hKmem.1, hKmem.2, ?_, ?_, ?_, ?_⟩
    · ext H; simp only [Set.mem_insert_iff]
      refine ⟨fun hHF ↦ ?_, fun h ↦ h.elim (fun hEq ↦ hEq ▸ hKmem.1) (fun h' ↦ hle h')⟩
      by_cases hHF' : H ∈ F'.carrier
      · exact Or.inr hHF'
      · exact Or.inl (show H ∈ ({K} : Set (ClosedTorusSubgroup r)) from hdiff ▸ ⟨hHF, hHF'⟩)
    · intro H hHK; by_contra hHF'
      exact hHK.ne (show H ∈ ({K} : Set (ClosedTorusSubgroup r)) from
        hdiff ▸ ⟨F.down_closed hHK.le hKmem.1, hHF'⟩)
    · intro L hLF hKL; by_contra hne
      have hLF' : L ∈ F' := by
        by_contra hnot
        exact hne (show L ∈ ({K} : Set (ClosedTorusSubgroup r)) from hdiff ▸ ⟨hLF, hnot⟩)
      exact hKmem.2 (F'.down_closed hKL hLF')
    · intro H; change H ∈ F.carrier \ F'.carrier ↔ H = K; rw [hdiff, Set.mem_singleton_iff]
  · rintro ⟨hKF, hKF', hEq, _, _, _⟩
    refine ⟨fun H hHF' ↦ ?_, ?_⟩
    · change H ∈ F.carrier; rw [hEq]; exact Or.inr hHF'
    · ext H; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hHF, hHF'⟩ ↦ (hEq ▸ hHF).resolve_right hHF', fun hH ↦ hH ▸ ⟨hKF, hKF'⟩⟩

/-- Every closed subgroup `K ≤ T^r` is isolated by the canonical adjacent pair
`ℱ(< K) ⊂ ℱ(≤ K)`. -/
theorem isAdjacentIsotropyPair_strict_principal {r : ℕ} (K : ClosedTorusSubgroup r) :
    IsAdjacentIsotropyPair (strictSubgroupFamily K) (principalIsotropyFamily K) K := by
  refine ⟨fun H hH ↦ ?_, ?_⟩
  · change H < K at hH; exact le_of_lt hH
  ext H; simp only [Set.mem_sdiff, Set.mem_singleton_iff]; change (H ≤ K ∧ ¬ H < K) ↔ H = K
  exact ⟨fun ⟨hle, hnlt⟩ ↦ le_antisymm hle (by
    by_contra hne; exact hnlt (lt_of_le_of_ne hle fun hEq ↦ hne (hEq ▸ le_rfl))),
    fun h ↦ h ▸ ⟨le_rfl, lt_irrefl H⟩⟩

/-! ### Connected Closed Subgroups and Zariski-Type Specialization Preorder -/

/-- The subtype of connected closed subgroups `H ≤ T^r` (`H⁰ = H`). -/
abbrev ConnectedTorusSubgroup (r : ℕ) : Type :=
  { H : ClosedTorusSubgroup r // H.IsConnected }

/-- The Zariski-type specialization preorder on connected closed subgroups of `T^r`:
`H₁` specializes to `H₂` iff `H₁ ≤ H₂` (equivalently `H₂^⊥ ≤ H₁^⊥`). -/
def ZariskiSpecializes {r : ℕ} (H₁ H₂ : ConnectedTorusSubgroup r) : Prop := H₁.1 ≤ H₂.1

theorem zariskiSpecializes_def {r : ℕ} (H₁ H₂ : ConnectedTorusSubgroup r) :
    ZariskiSpecializes H₁ H₂ = (H₁.1 ≤ H₂.1) := by rfl

theorem zariskiSpecializes_refl {r : ℕ} (H : ConnectedTorusSubgroup r) :
    ZariskiSpecializes H H := le_rfl

theorem zariskiSpecializes_trans {r : ℕ} {H₁ H₂ H₃ : ConnectedTorusSubgroup r}
    (h₁₂ : ZariskiSpecializes H₁ H₂) (h₂₃ : ZariskiSpecializes H₂ H₃) :
    ZariskiSpecializes H₁ H₃ := le_trans h₁₂ h₂₃

theorem zariskiSpecializes_antisymm {r : ℕ} {H₁ H₂ : ConnectedTorusSubgroup r}
    (h₁₂ : ZariskiSpecializes H₁ H₂) (h₂₁ : ZariskiSpecializes H₂ H₁) :
    H₁ = H₂ := Subtype.ext (le_antisymm h₁₂ h₂₁)

/-- Every strictly increasing Zariski specialization chain `H_0 < H_1 < ⋯ < H_k` of connected
closed subgroups of `T^r` has length `k ≤ r`. -/
theorem zariskiSpecialization_chain_length_le_rank {r k : ℕ}
    (chain : Fin (k + 1) → ConnectedTorusSubgroup r)
    (hstrict : ∀ i : Fin k, (chain i.castSucc).1 < (chain i.succ).1) : k ≤ r := by
  have hdim_step : ∀ m : ℕ, (hm : m ≤ k) → m ≤ (chain ⟨m, Nat.lt_succ_of_le hm⟩).1.dim := by
    intro m; induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hjk
      have hdim_lt := ClosedTorusSubgroup.dim_lt_of_lt
        (chain ⟨j + 1, Nat.lt_succ_of_le hjk⟩).2 (hstrict ⟨j, hjk⟩)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_of_succ_le hjk)) hdim_lt)
  exact le_trans (hdim_step k le_rfl) (chain ⟨k, Nat.lt_succ_self k⟩).1.dim_le

/-! ### Standard Coordinate Subtori, Circle Cyclic Subgroups, and Non-Vacuity Witnesses -/

/-- The coordinate sublattice of characters vanishing on the first `d` coordinates of `T^r`. -/
def coordinateCharacterSublattice (r d : ℕ) : AddSubgroup (CharacterLattice r) where
  carrier := { χ : CharacterLattice r | ∀ i : Fin r, i.1 < d → χ i = 0 }
  zero_mem' _ _ := rfl
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  neg_mem' ha i hi := by simp [ha i hi]

theorem isSaturatedLattice_coordinateCharacterSublattice (r d : ℕ) :
    IsSaturatedLattice r (coordinateCharacterSublattice r d) := by
  rw [isSaturatedLattice_iff]; intro χ n hn hmem i hi
  have h0 := hmem i hi; simp only [Pi.smul_apply, zsmul_eq_mul, mul_eq_zero] at h0
  exact h0.resolve_left (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn))

/-- The standard `d`-dimensional coordinate subtorus `T^d × {0} ≤ T^r` (for `d ≤ r`). -/
def coordinateSubtorus (r d : ℕ) : ConnectedTorusSubgroup r :=
  ⟨ClosedTorusSubgroup.ofCharacterSubgroup r (coordinateCharacterSublattice r d), by
    rw [ClosedTorusSubgroup.isConnected_iff_isSaturated]
    simpa [(torusSubgroup_characterLattice_duality r).2.1] using
      isSaturatedLattice_coordinateCharacterSublattice r d⟩

theorem mem_characterAnnihilator_coordinateSubtorus_iff (r d : ℕ) (χ : CharacterLattice r) :
    χ ∈ characterAnnihilator r (coordinateSubtorus r d).1.subgroup ↔
      ∀ i : Fin r, i.1 < d → χ i = 0 := by
  rw [coordinateSubtorus, ClosedTorusSubgroup.ofCharacterSubgroup_subgroup,
    (torusSubgroup_characterLattice_duality r).2.1]; rfl

theorem coordinateSubtorus_strictMono (r : ℕ) :
    ∀ i : Fin r, (coordinateSubtorus r i.1).1 < (coordinateSubtorus r (i.1 + 1)).1 := by
  intro i; rw [lt_iff_le_and_ne]; constructor
  · rw [(torusSubgroup_characterLattice_duality r).2.2]
    simp only [coordinateSubtorus, ClosedTorusSubgroup.ofCharacterSubgroup_subgroup,
      (torusSubgroup_characterLattice_duality r).2.1]
    exact fun _ hχ j hj ↦ hχ j (Nat.lt_succ_of_lt hj)
  · intro heq
    have hEq := congrArg (fun K : ClosedTorusSubgroup r ↦ characterAnnihilator r K.subgroup) heq
    simp only [coordinateSubtorus, ClosedTorusSubgroup.ofCharacterSubgroup_subgroup,
      (torusSubgroup_characterLattice_duality r).2.1] at hEq
    have hmem : (Pi.single i (1 : ℤ) : CharacterLattice r) ∈
        coordinateCharacterSublattice r i.1 := fun j hj ↦
      Pi.single_eq_of_ne (fun hji ↦ (ne_of_lt hj) (congrArg Fin.val hji)) 1
    rw [hEq] at hmem; simpa using hmem i (Nat.lt_succ_self i.1)

/-- The finite cyclic subgroup `C_n = (nℤ)^⊥ ≤ T^1` for `n : ℕ`. -/
def circleCyclicSubgroup (n : ℕ) : ClosedTorusSubgroup 1 :=
  ClosedTorusSubgroup.ofCharacterSubgroup 1
    { carrier := { χ : CharacterLattice 1 | (n : ℤ) ∣ χ 0 }
      zero_mem' := dvd_zero _
      add_mem' := fun ha hb ↦ dvd_add ha hb
      neg_mem' := fun ha ↦ dvd_neg.mpr ha }

theorem mem_characterAnnihilator_circleCyclicSubgroup (n : ℕ) (χ : CharacterLattice 1) :
    χ ∈ characterAnnihilator 1 (circleCyclicSubgroup n).subgroup ↔ (n : ℤ) ∣ χ 0 := by
  rw [circleCyclicSubgroup, ClosedTorusSubgroup.ofCharacterSubgroup_subgroup,
    (torusSubgroup_characterLattice_duality 1).2.1]
  rfl

theorem circleCyclicSubgroup_dim_zero {n : ℕ} (hn : 0 < n) : (circleCyclicSubgroup n).dim = 0 := by
  rw [ClosedTorusSubgroup.dim_eq_zero_iff_identityComponent_eq_bot]
  apply (torusSubgroupCharacterOrderIso 1).injective; apply OrderDual.ofDual.injective
  simp only [ClosedTorusSubgroup.characterAnnihilator_identityComponent,
    ClosedTorusSubgroup.bot_subgroup, characterAnnihilator_bot,
    torusSubgroupCharacterOrderIso_apply]
  rw [eq_top_iff]; intro χ _
  exact ⟨n, hn, by rw [mem_characterAnnihilator_circleCyclicSubgroup]; exact dvd_mul_right _ _⟩

theorem circleCyclicSubgroup_injective : Function.Injective circleCyclicSubgroup := by
  intro m n hEq
  have h1 : (m : ℤ) ∣ (n : ℤ) := by
    have hmem : (fun _ : Fin 1 ↦ (n : ℤ)) ∈
        characterAnnihilator 1 (circleCyclicSubgroup n).subgroup := by
      rw [mem_characterAnnihilator_circleCyclicSubgroup]
    rw [← hEq, mem_characterAnnihilator_circleCyclicSubgroup] at hmem; exact hmem
  have h2 : (n : ℤ) ∣ (m : ℤ) := by
    have hmem : (fun _ : Fin 1 ↦ (m : ℤ)) ∈
        characterAnnihilator 1 (circleCyclicSubgroup m).subgroup := by
      rw [mem_characterAnnihilator_circleCyclicSubgroup]
    rw [hEq, mem_characterAnnihilator_circleCyclicSubgroup] at hmem; exact hmem
  exact Int.ofNat.inj (Int.dvd_antisymm (Int.natCast_nonneg _) (Int.natCast_nonneg _) h1 h2)

/-- Classification of finite (dimension-`0`) closed subgroups of the circle `T^1`: every
dimension-`0` closed subgroup `K ≤ T^1` equals `circleCyclicSubgroup n` for a unique `n : ℕ+`. -/
theorem existsUnique_circleCyclicSubgroup_of_dim_zero {K : ClosedTorusSubgroup 1}
    (hdim : K.dim = 0) : ∃! n : ℕ+, K = circleCyclicSubgroup n.1 := by
  let I : Ideal ℤ :=
    { carrier := { a : ℤ | (fun _ : Fin 1 ↦ a) ∈ characterAnnihilator 1 K.subgroup }
      add_mem' := fun ha hb ↦ (characterAnnihilator 1 K.subgroup).add_mem ha hb
      zero_mem' := (characterAnnihilator 1 K.subgroup).zero_mem
      smul_mem' := fun c a hx ↦ by
        have h := (characterAnnihilator 1 K.subgroup).zsmul_mem hx c
        convert h using 1 }
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal I
  have hg_ne : g ≠ 0 := by
    intro h0
    have hbot : characterAnnihilator 1 K.subgroup = ⊥ := by
      rw [eq_bot_iff]; intro χ hχ
      have hmem : χ 0 ∈ I := by
        change (fun _ : Fin 1 ↦ χ 0) ∈ characterAnnihilator 1 K.subgroup
        have : (fun _ : Fin 1 ↦ χ 0) = χ := funext fun i ↦ by fin_cases i; rfl
        rwa [this]
      rw [hg, h0, Ideal.submodule_span_eq, Ideal.span_singleton_zero, Ideal.mem_bot] at hmem
      rw [AddSubgroup.mem_bot]; ext i; fin_cases i; exact hmem
    have htop : K = ⊤ := (torusSubgroupCharacterOrderIso 1).injective
      (OrderDual.ofDual.injective (by simp [hbot]))
    rw [htop, ClosedTorusSubgroup.dim_top] at hdim; omega
  let n : ℕ+ := ⟨g.natAbs, Int.natAbs_pos.mpr hg_ne⟩
  have hKeq : K = circleCyclicSubgroup n.1 := by
    apply (torusSubgroupCharacterOrderIso 1).injective; apply OrderDual.ofDual.injective
    ext χ
    simp only [torusSubgroupCharacterOrderIso_apply, mem_characterAnnihilator_circleCyclicSubgroup]
    have hχeq : (fun _ : Fin 1 ↦ χ 0) = χ := funext fun i ↦ by fin_cases i; rfl
    change (χ ∈ characterAnnihilator 1 K.subgroup) ↔ ((g.natAbs : ℤ) ∣ χ 0)
    rw [← hχeq]; change χ 0 ∈ I ↔ _; rw [hg, Ideal.submodule_span_eq, Ideal.mem_span_singleton]
    exact Int.natAbs_dvd.symm
  exact ⟨n, hKeq, fun m hm ↦ Subtype.ext (circleCyclicSubgroup_injective (hm.symm.trans hKeq))⟩

example :
    ∃ K : ClosedTorusSubgroup 1,
      K ≠ ⊥ ∧ K ≠ ⊤ ∧ Finite K.subgroup ∧ K.dim = 0 ∧
        IsAdjacentIsotropyPair (strictSubgroupFamily K) (principalIsotropyFamily K) K := by
  refine ⟨circleCyclicSubgroup 2, ?_, ?_, ?_, circleCyclicSubgroup_dim_zero (by norm_num),
    isAdjacentIsotropyPair_strict_principal _⟩
  · intro hbot
    have hEq := congrArg (fun M : ClosedTorusSubgroup 1 ↦
      characterAnnihilator 1 M.subgroup) hbot
    have hmem : (fun _ : Fin 1 ↦ (1 : ℤ)) ∈
        characterAnnihilator 1 (circleCyclicSubgroup 2).subgroup := by
      rw [hEq, ClosedTorusSubgroup.bot_subgroup, characterAnnihilator_bot]; trivial
    rw [mem_characterAnnihilator_circleCyclicSubgroup] at hmem
    exact (by decide : ¬ ((2 : ℤ) ∣ 1)) hmem
  · intro htop
    have hdim := congrArg ClosedTorusSubgroup.dim htop
    rw [circleCyclicSubgroup_dim_zero (by norm_num), ClosedTorusSubgroup.dim_top] at hdim; omega
  · exact ClosedTorusSubgroup.finite_of_dim_eq_zero (circleCyclicSubgroup_dim_zero (by norm_num))

example :
    ∃ (H₀ H₁ H₂ : ConnectedTorusSubgroup 2),
      H₀.1 < H₁.1 ∧ H₁.1 < H₂.1 ∧ H₀.1.dim = 0 ∧ H₁.1.dim = 1 ∧ H₂.1.dim = 2 := by
  have h01 : (coordinateSubtorus 2 0).1 < (coordinateSubtorus 2 1).1 :=
    coordinateSubtorus_strictMono 2 ⟨0, by omega⟩
  have h12 : (coordinateSubtorus 2 1).1 < (coordinateSubtorus 2 2).1 :=
    coordinateSubtorus_strictMono 2 ⟨1, by omega⟩
  have hd01 := ClosedTorusSubgroup.dim_lt_of_lt (coordinateSubtorus 2 1).2 h01
  have hd12 := ClosedTorusSubgroup.dim_lt_of_lt (coordinateSubtorus 2 2).2 h12
  have hle2 := (coordinateSubtorus 2 2).1.dim_le
  exact ⟨coordinateSubtorus 2 0, coordinateSubtorus 2 1, coordinateSubtorus 2 2,
    h01, h12, by omega, by omega, by omega⟩

end

end PaperLib.AlgebraicTopology.GreenleesRationalTorus
