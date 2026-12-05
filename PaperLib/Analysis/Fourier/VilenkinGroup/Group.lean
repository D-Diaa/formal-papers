module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Instances.ZMod

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Vilenkin Groups: Algebraic, Topological, and Shift Structure

For an integer $p \ge 2$ (`[Fact (1 < p)]`, with basic algebraic definitions requiring at most
`NeZero p`), the Vilenkin group $G_p$ consists of doubly-infinite sequences
$x = (x_j)_{j \in \mathbb{Z}}$ with entries $x_j \in \mathbb{Z}/p\mathbb{Z}$ satisfying $x_j = 0$
for all sufficiently negative $j < k(x)$, under coordinatewise addition modulo $p$.

The nested subgroups $U_l = \{x \in G_p : \forall j \le l,\, x_j = 0\}$ ($l \in \mathbb{Z}$) form a
clopen neighborhood basis of $0$. Every $x \in G_p$ decomposes uniquely as $x = h + u$ with
$h \in H = \{x \in G_p : \forall j > 0,\, x_j = 0\}$ (discrete, countable, and bijectively
identified with $\mathbb{N}$ via the base-$p$ map $\lambda(x) = \sum_{j \in \mathbb{Z}} x_j p^{-j}$)
and $u \in U = U_0 \cong \prod_{n \in \mathbb{N}} \mathbb{Z}/p\mathbb{Z}$ (compact and open).
Thus $G_p$ is a second-countable, locally compact, $\sigma$-compact Hausdorff topological abelian
group equipped with the bilateral shift topological automorphism $(Ax)_j = x_{j+1}$.

## Main declarations

* `PaperLib.VilenkinGroup`: the Vilenkin group carrier of left-vanishing `ℤ → ZMod p` sequences,
  with `AddCommGroup` structure.
* `PaperLib.VilenkinGroup.splitEquiv`: canonical additive equivalence
  `VilenkinGroup p ≃+ ((ℕ →₀ ZMod p) × (ℕ → ZMod p))`.
* `PaperLib.VilenkinGroup.openSubgroup`, `PaperLib.VilenkinGroup.compactSubgroup`,
  `PaperLib.VilenkinGroup.discreteSubgroup`: the clopen filtration `U_l`, compact open subgroup
  `U = U_0`, and discrete subgroup `H`.
* `PaperLib.VilenkinGroup.nhds_hasBasis_openSubgroup`,
  `PaperLib.VilenkinGroup.instLocallyCompactSpace`,
  `PaperLib.VilenkinGroup.instSecondCountableTopology`,
  `PaperLib.VilenkinGroup.instSigmaCompactSpace`: topological properties of `VilenkinGroup p`.
* `PaperLib.VilenkinGroup.discreteNatEquiv`, `PaperLib.VilenkinGroup.discreteOfNat`,
  `PaperLib.VilenkinGroup.basePVal`: the base-$p$ enumeration `h_[α]` (`ℕ ≃ discreteSubgroup p`)
  and evaluation map `λ`.
* `PaperLib.VilenkinGroup.shiftAut`, `PaperLib.VilenkinGroup.shiftZPow`,
  `PaperLib.VilenkinGroup.cellSet`: the bilateral shift automorphism `A`, its integer powers
  `A^n`, and shifted-scaled compact open cells `U_{n, α}`.
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace PaperLib

/-- The Vilenkin group `G_p` of doubly-infinite sequences `x : ℤ → ZMod p` with `x j = 0` for all
sufficiently negative indices `j < k`. -/
@[ext]
structure VilenkinGroup (p : ℕ) where
  /-- The `ℤ`-indexed coordinate sequence modulo `p`. -/
  coord : ℤ → ZMod p
  /-- Left-vanishing cutoff condition: `coord j = 0` for all `j < k`. -/
  eventually_zero : ∃ k : ℤ, ∀ j < k, coord j = 0

namespace VilenkinGroup

section Algebraic

variable {p : ℕ}

instance : Zero (VilenkinGroup p) :=
  ⟨⟨0, ⟨0, fun _ _ ↦ rfl⟩⟩⟩

@[simp, grind =]
theorem zero_coord (j : ℤ) : (0 : VilenkinGroup p).coord j = 0 := rfl

instance : Add (VilenkinGroup p) :=
  ⟨fun x y ↦ ⟨x.coord + y.coord, by
    obtain ⟨kx, hkx⟩ := x.eventually_zero
    obtain ⟨ky, hky⟩ := y.eventually_zero
    exact ⟨min kx ky, fun j hj ↦ by
      simp [hkx j (hj.trans_le (min_le_left _ _)), hky j (hj.trans_le (min_le_right _ _))]⟩⟩⟩

@[simp, grind =]
theorem add_coord (x y : VilenkinGroup p) (j : ℤ) :
    (x + y).coord j = x.coord j + y.coord j := rfl

instance : Neg (VilenkinGroup p) :=
  ⟨fun x ↦ ⟨-x.coord, by
    obtain ⟨kx, hkx⟩ := x.eventually_zero
    exact ⟨kx, fun j hj ↦ by simp [hkx j hj]⟩⟩⟩

@[simp, grind =]
theorem neg_coord (x : VilenkinGroup p) (j : ℤ) : (-x).coord j = -x.coord j := rfl

instance : Sub (VilenkinGroup p) :=
  ⟨fun x y ↦ ⟨x.coord - y.coord, by
    obtain ⟨kx, hkx⟩ := x.eventually_zero
    obtain ⟨ky, hky⟩ := y.eventually_zero
    exact ⟨min kx ky, fun j hj ↦ by
      simp [hkx j (hj.trans_le (min_le_left _ _)), hky j (hj.trans_le (min_le_right _ _))]⟩⟩⟩

@[simp, grind =]
theorem sub_coord (x y : VilenkinGroup p) (j : ℤ) :
    (x - y).coord j = x.coord j - y.coord j := rfl

instance : SMul ℕ (VilenkinGroup p) :=
  ⟨fun n x ↦ ⟨n • x.coord, by
    obtain ⟨kx, hkx⟩ := x.eventually_zero
    exact ⟨kx, fun j hj ↦ by simp [hkx j hj]⟩⟩⟩

instance : SMul ℤ (VilenkinGroup p) :=
  ⟨fun n x ↦ ⟨n • x.coord, by
    obtain ⟨kx, hkx⟩ := x.eventually_zero
    exact ⟨kx, fun j hj ↦ by simp [hkx j hj]⟩⟩⟩

@[simp, grind =]
theorem nsmul_coord (n : ℕ) (x : VilenkinGroup p) (j : ℤ) :
    (n • x).coord j = n • x.coord j := rfl

@[simp, grind =]
theorem zsmul_coord (n : ℤ) (x : VilenkinGroup p) (j : ℤ) :
    (n • x).coord j = n • x.coord j := rfl

instance : AddCommGroup (VilenkinGroup p) :=
  Function.Injective.addCommGroup coord (fun _ _ h ↦ VilenkinGroup.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Inhabited (VilenkinGroup p) := ⟨0⟩

/-- Coordinate evaluation at index `j : ℤ` as an additive group homomorphism. -/
@[expose] def evalHom (p : ℕ) (j : ℤ) : VilenkinGroup p →+ ZMod p where
  toFun x := x.coord j
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem evalHom_apply (j : ℤ) (x : VilenkinGroup p) : evalHom p j x = x.coord j := rfl

/-- The additive subgroup `U_l = {x : VilenkinGroup p | ∀ j ≤ l, x.coord j = 0}` for `l : ℤ`. -/
@[expose] def subgroupFiltration (p : ℕ) (l : ℤ) : AddSubgroup (VilenkinGroup p) where
  carrier := {x | ∀ j ≤ l, x.coord j = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy j hj := by simp [hx j hj, hy j hj]
  neg_mem' hx j hj := by simp [hx j hj]

@[grind =]
theorem mem_subgroupFiltration_iff (l : ℤ) (x : VilenkinGroup p) :
    x ∈ subgroupFiltration p l ↔ ∀ j ≤ l, x.coord j = 0 := Iff.rfl

theorem subgroupFiltration_antitone : Antitone (subgroupFiltration p) :=
  fun _ _ hle _ hx j hj ↦ hx j (hj.trans hle)

/-- The discrete subgroup `H = {x : VilenkinGroup p | ∀ j > 0, x.coord j = 0}`. -/
@[expose] def discreteSubgroup (p : ℕ) : AddSubgroup (VilenkinGroup p) where
  carrier := {x | ∀ j : ℤ, 0 < j → x.coord j = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy j hj := by simp [hx j hj, hy j hj]
  neg_mem' hx j hj := by simp [hx j hj]

@[grind =]
theorem mem_discreteSubgroup_iff (x : VilenkinGroup p) :
    x ∈ discreteSubgroup p ↔ ∀ j : ℤ, 0 < j → x.coord j = 0 := Iff.rfl

end Algebraic

section Splitting

variable (p : ℕ)

/-- Canonical additive equivalence splitting `VilenkinGroup p` at coordinate `0` into its
nonpositive-index discrete part `(ℕ →₀ ZMod p)` and positive-index compact part `(ℕ → ZMod p)`. -/
@[expose] noncomputable def splitEquiv :
    VilenkinGroup p ≃+ ((ℕ →₀ ZMod p) × (ℕ → ZMod p)) where
  toFun x :=
    (Finsupp.onFinset
      (Finset.range (Int.toNat (1 - Classical.choose x.eventually_zero)))
      (fun n ↦ x.coord (-(n : ℤ)))
      (fun n hn ↦ by
        rw [Finset.mem_range]
        by_contra hge
        have hk := Classical.choose_spec x.eventually_zero
        exact hn (hk (-(n : ℤ)) (by omega))),
     fun n : ℕ ↦ x.coord ((n : ℤ) + 1))
  invFun q :=
    { coord := fun j ↦ if j ≤ 0 then q.1 (-j).toNat else q.2 (j - 1).toNat
      eventually_zero := by
        classical
        refine ⟨-(↑(q.1.support.sup id + 1) : ℤ), fun j hj ↦ ?_⟩
        have hj0 : j ≤ 0 := by omega
        simp only [hj0, ↓reduceIte]
        by_contra hne
        have hmem : (-j).toNat ∈ q.1.support := Finsupp.mem_support_iff.mpr hne
        have hle : (-j).toNat ≤ q.1.support.sup id := Finset.le_sup (f := id) hmem
        have hneg : ((-j).toNat : ℤ) = -j := Int.toNat_of_nonneg (by omega)
        exact absurd hle (not_le.mpr (by omega)) }
  left_inv x := by
    ext j
    by_cases hj : j ≤ 0
    · simp only [hj, ↓reduceIte, Finsupp.onFinset_apply]
      congr 1; have h1 : ((-j).toNat : ℤ) = -j := Int.toNat_of_nonneg (by omega); omega
    · have hjpos : 0 < j := not_le.mp hj
      simp only [hj, ↓reduceIte]
      congr 1; have h1 : ((j - 1).toNat : ℤ) = j - 1 := Int.toNat_of_nonneg (by omega); omega
  right_inv q := by
    rcases q with ⟨h, u⟩
    ext n
    · simp only [Finsupp.onFinset_apply]
      have h0 : -(n : ℤ) ≤ 0 := by omega
      simp [h0]
    · simp only
      have h0 : ¬ ((n : ℤ) + 1 ≤ 0) := by omega
      simp [h0]
  map_add' x y := by
    ext n <;> simp [Finsupp.onFinset_apply]

@[simp, grind =]
theorem splitEquiv_apply_fst (x : VilenkinGroup p) (n : ℕ) :
    (splitEquiv p x).1 n = x.coord (-(n : ℤ)) := rfl

@[simp, grind =]
theorem splitEquiv_apply_snd (x : VilenkinGroup p) (n : ℕ) :
    (splitEquiv p x).2 n = x.coord ((n : ℤ) + 1) := rfl

@[simp, grind =]
theorem splitEquiv_symm_coord_nonpos (q : (ℕ →₀ ZMod p) × (ℕ → ZMod p)) {j : ℤ} (hj : j ≤ 0) :
    ((splitEquiv p).symm q).coord j = q.1 (-j).toNat := by
  simp [splitEquiv, hj]

@[simp, grind =]
theorem splitEquiv_symm_coord_pos (q : (ℕ →₀ ZMod p) × (ℕ → ZMod p)) {j : ℤ} (hj : 0 < j) :
    ((splitEquiv p).symm q).coord j = q.2 (j - 1).toNat := by
  simp [splitEquiv, not_le.mpr hj]

/-- Characterization of `discreteSubgroup` via vanishing positive-index coordinates in
`splitEquiv`. -/
theorem mem_discreteSubgroup_iff_snd_eq_zero (x : VilenkinGroup p) :
    x ∈ discreteSubgroup p ↔ (splitEquiv p x).2 = 0 := by
  constructor
  · intro hx; ext n; exact hx _ (by omega)
  · intro hx j hj
    have h0 := congrFun hx (j - 1).toNat
    simp only [splitEquiv_apply_snd, Pi.zero_apply] at h0
    have h1 : ((j - 1).toNat : ℤ) + 1 = j := by
      have := Int.toNat_of_nonneg (show 0 ≤ j - 1 by omega); omega
    rwa [h1] at h0

/-- Characterization of `subgroupFiltration p 0` via vanishing nonpositive-index coordinates in
`splitEquiv`. -/
theorem mem_subgroupFiltration_zero_iff_fst_eq_zero (x : VilenkinGroup p) :
    x ∈ subgroupFiltration p 0 ↔ (splitEquiv p x).1 = 0 := by
  constructor
  · intro hx; ext n; exact hx _ (by omega)
  · intro hx j hj
    have h0 := DFunLike.congr_fun hx (-j).toNat
    simp only [splitEquiv_apply_fst, Finsupp.coe_zero, Pi.zero_apply] at h0
    have h1 : (-((-j).toNat : ℤ)) = j := by
      have := Int.toNat_of_nonneg (show 0 ≤ -j by omega); omega
    rwa [h1] at h0

end Splitting

section Topology

variable (p : ℕ)

@[instance_reducible]
noncomputable instance instTopologicalSpace : TopologicalSpace (VilenkinGroup p) :=
  TopologicalSpace.induced (fun x : VilenkinGroup p ↦ (splitEquiv p x).1) ⊥ ⊓
    TopologicalSpace.induced (fun x : VilenkinGroup p ↦ (splitEquiv p x).2) inferInstance

/-- Discrete topology on finitely supported nonpositive-index coordinates. -/
@[instance_reducible]
local instance instTopologicalSpaceFinsupp : TopologicalSpace (ℕ →₀ ZMod p) := ⊥

local instance instDiscreteTopologyFinsupp : DiscreteTopology (ℕ →₀ ZMod p) := ⟨rfl⟩

local instance instIsTopologicalAddGroupFinsupp : IsTopologicalAddGroup (ℕ →₀ ZMod p) :=
  { continuous_add := continuous_of_discreteTopology
    continuous_neg := continuous_of_discreteTopology }

private lemma splitProd_continuous_toFun : Continuous (splitEquiv p) := by
  rw [continuous_prodMk]
  refine ⟨continuous_iff_le_induced.mpr ?_, continuous_iff_le_induced.mpr ?_⟩
  · exact inf_le_left
  · exact inf_le_right

private lemma splitProd_continuous_invFun : Continuous (splitEquiv p).symm := by
  rw [instTopologicalSpace]
  refine continuous_inf_rng.mpr ⟨continuous_induced_rng.mpr ?_, continuous_induced_rng.mpr ?_⟩
  · simpa [Function.comp_def] using continuous_fst
  · simpa [Function.comp_def] using continuous_snd

private noncomputable def splitHomeomorphAux :
    VilenkinGroup p ≃ₜ ((ℕ →₀ ZMod p) × (ℕ → ZMod p)) where
  toEquiv := (splitEquiv p).toEquiv
  continuous_toFun := splitProd_continuous_toFun p
  continuous_invFun := splitProd_continuous_invFun p

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (VilenkinGroup p) := by
  have hcont_add : Continuous (fun q : VilenkinGroup p × VilenkinGroup p ↦ q.1 + q.2) := by
    have heq : (fun q : VilenkinGroup p × VilenkinGroup p ↦ q.1 + q.2) =
        (splitHomeomorphAux p).symm ∘
          (fun r : ((ℕ →₀ ZMod p) × (ℕ → ZMod p)) × ((ℕ →₀ ZMod p) × (ℕ → ZMod p)) ↦ r.1 + r.2) ∘
          Prod.map (splitHomeomorphAux p) (splitHomeomorphAux p) := by
      ext ⟨x, y⟩ : 1
      change x + y = (splitEquiv p).symm (splitEquiv p x + splitEquiv p y)
      rw [← map_add, AddEquiv.symm_apply_apply]
    rw [heq]
    exact (splitHomeomorphAux p).symm.continuous.comp
      (continuous_add.comp ((splitHomeomorphAux p).continuous.prodMap
        (splitHomeomorphAux p).continuous))
  have hcont_neg : Continuous (fun x : VilenkinGroup p ↦ -x) := by
    have heq : (fun x : VilenkinGroup p ↦ -x) =
        (splitHomeomorphAux p).symm ∘
          (fun r : (ℕ →₀ ZMod p) × (ℕ → ZMod p) ↦ -r) ∘ (splitHomeomorphAux p) := by
      ext x : 1
      change -x = (splitEquiv p).symm (-splitEquiv p x)
      rw [← map_neg, AddEquiv.symm_apply_apply]
    rw [heq]
    exact (splitHomeomorphAux p).symm.continuous.comp
      (continuous_neg.comp (splitHomeomorphAux p).continuous)
  exact { continuous_add := hcont_add, continuous_neg := hcont_neg }

@[fun_prop]
theorem continuous_evalHom (j : ℤ) : Continuous (evalHom p j) := by
  have hsplit := (splitHomeomorphAux p).continuous
  by_cases hj : j ≤ 0
  · have h1 : (-((-j).toNat : ℤ)) = j := by
      have := Int.toNat_of_nonneg (show 0 ≤ -j by omega); omega
    have heq : (evalHom p j : VilenkinGroup p → ZMod p) =
        (fun f : ℕ →₀ ZMod p ↦ f (-j).toNat) ∘ Prod.fst ∘ (splitHomeomorphAux p) := by
      ext x
      simp only [Function.comp_apply, evalHom_apply]
      change x.coord j = (splitEquiv p x).1 (-j).toNat
      rw [splitEquiv_apply_fst, h1]
    rw [heq]
    exact continuous_of_discreteTopology.comp (continuous_fst.comp hsplit)
  · have hjpos : 0 < j := not_le.mp hj
    have h1 : (((j - 1).toNat : ℤ) + 1) = j := by
      have := Int.toNat_of_nonneg (show 0 ≤ j - 1 by omega); omega
    have heq : (evalHom p j : VilenkinGroup p → ZMod p) =
        (fun u : ℕ → ZMod p ↦ u (j - 1).toNat) ∘ Prod.snd ∘ (splitHomeomorphAux p) := by
      ext x
      simp only [Function.comp_apply, evalHom_apply]
      change x.coord j = (splitEquiv p x).2 (j - 1).toNat
      rw [splitEquiv_apply_snd, h1]
    rw [heq]
    exact (continuous_apply _).comp (continuous_snd.comp hsplit)

theorem isOpen_subgroupFiltration (l : ℤ) :
    IsOpen (subgroupFiltration p l : Set (VilenkinGroup p)) := by
  let hsplit := splitHomeomorphAux p
  rw [← hsplit.isOpen_image]
  have himg : hsplit '' (subgroupFiltration p l : Set (VilenkinGroup p)) =
      ({h : ℕ →₀ ZMod p | ∀ n : ℕ, -(n : ℤ) ≤ l → h n = 0} ×ˢ
        {u : ℕ → ZMod p | ∀ n : ℕ, (n : ℤ) + 1 ≤ l → u n = 0}) := by
    ext ⟨h, u⟩
    simp only [mem_image, SetLike.mem_coe, mem_subgroupFiltration_iff, mem_prod, mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, hxq⟩
      have heq : x = hsplit.symm (h, u) := by rw [← hxq, hsplit.symm_apply_apply]
      subst heq
      have hsymm : ∀ j, (hsplit.symm (h, u)).coord j = ((splitEquiv p).symm (h, u)).coord j :=
        fun _ ↦ rfl
      refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
      · have h0 : -(n : ℤ) ≤ 0 := by omega
        have h1 : (-(-(n : ℤ))).toNat = n := by omega
        have hx' := hx (-(n : ℤ)) hn
        rw [hsymm, splitEquiv_symm_coord_nonpos p _ h0, h1] at hx'
        exact hx'
      · have h0 : (0 : ℤ) < (n : ℤ) + 1 := by omega
        have h1 : ((n : ℤ) + 1 - 1).toNat = n := by omega
        have hx' := hx ((n : ℤ) + 1) hn
        rw [hsymm, splitEquiv_symm_coord_pos p _ h0, h1] at hx'
        exact hx'
    · rintro ⟨hh, hu⟩
      refine ⟨hsplit.symm (h, u), fun j hj ↦ ?_, hsplit.apply_symm_apply _⟩
      have hsymm : (hsplit.symm (h, u)).coord j = ((splitEquiv p).symm (h, u)).coord j := rfl
      rw [hsymm]
      by_cases hj0 : j ≤ 0
      · rw [splitEquiv_symm_coord_nonpos p _ hj0]
        have h1 : ((-j).toNat : ℤ) = -j := Int.toNat_of_nonneg (by omega)
        exact hh (-j).toNat (by omega)
      · rw [splitEquiv_symm_coord_pos p _ (not_le.mp hj0)]
        have h1 : ((j - 1).toNat : ℤ) = j - 1 := Int.toNat_of_nonneg (by omega)
        exact hu (j - 1).toNat (by omega)
  rw [himg]
  refine IsOpen.prod (isOpen_discrete _) ?_
  by_cases hl : l ≤ 0
  · have huniv : {u : ℕ → ZMod p | ∀ n : ℕ, (n : ℤ) + 1 ≤ l → u n = 0} = Set.univ := by
      ext u; simp only [mem_ofPred_eq, mem_univ, iff_true]; intro n hn; omega
    rw [huniv]; exact isOpen_univ
  · have hpi : {u : ℕ → ZMod p | ∀ n : ℕ, (n : ℤ) + 1 ≤ l → u n = 0} =
        Set.pi (Finset.range l.toNat : Set ℕ) (fun _ ↦ {(0 : ZMod p)}) := by
      have hl0 : (l.toNat : ℤ) = l := Int.toNat_of_nonneg (by omega)
      ext u; simp only [mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range,
        mem_singleton_iff]
      constructor
      · intro hu n hn; exact hu n (by omega)
      · intro hu n hn; exact hu n (by omega)
    rw [hpi]
    exact isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_discrete _

/-- The filtration `subgroupFiltration p l` bundled as `OpenAddSubgroup (VilenkinGroup p)`. -/
@[expose] noncomputable def openSubgroup (l : ℤ) : OpenAddSubgroup (VilenkinGroup p) where
  toAddSubgroup := subgroupFiltration p l
  isOpen' := isOpen_subgroupFiltration p l

/-- Definitional equation for `VilenkinGroup.openSubgroup`. -/
theorem openSubgroup_def (l : ℤ) :
    (openSubgroup p l : Set (VilenkinGroup p)) = {x | ∀ j ≤ l, x.coord j = 0} := rfl

@[grind =]
theorem mem_openSubgroup_iff (l : ℤ) (x : VilenkinGroup p) :
    x ∈ openSubgroup p l ↔ ∀ j ≤ l, x.coord j = 0 := Iff.rfl

/-- The canonical compact open subgroup `U = U_0 = {x | ∀ j ≤ 0, x.coord j = 0}`. -/
@[expose] noncomputable def compactSubgroup : OpenAddSubgroup (VilenkinGroup p) := openSubgroup p 0

/-- Equality between `compactSubgroup p` and `openSubgroup p 0`. -/
theorem compactSubgroup_eq_openSubgroup : compactSubgroup p = openSubgroup p 0 := rfl

@[grind =]
theorem mem_compactSubgroup_iff (x : VilenkinGroup p) :
    x ∈ compactSubgroup p ↔ ∀ j ≤ 0, x.coord j = 0 := Iff.rfl

/-- Antitonicity of the neighborhood filtration `openSubgroup p`. -/
theorem openSubgroup_antitone : Antitone (openSubgroup p) :=
  fun _ _ hle ↦ subgroupFiltration_antitone hle

/-- Each filtration subgroup `openSubgroup p l` is closed in `VilenkinGroup p`. -/
theorem isClosed_openSubgroup (l : ℤ) :
    IsClosed (openSubgroup p l : Set (VilenkinGroup p)) :=
  (openSubgroup p l).isClosed

/-- Zero-neighborhood basis property: the open subgroups `{U_l}_{l ∈ ℤ}` form a neighborhood basis
of `0` in `VilenkinGroup p`. -/
theorem nhds_zero_hasBasis_openSubgroup :
    (𝓝 (0 : VilenkinGroup p)).HasBasis (fun _ : ℤ ↦ True)
      (fun l ↦ (openSubgroup p l : Set (VilenkinGroup p))) := by
  let hsplit := splitHomeomorphAux p
  have h0 : hsplit 0 = (0, 0) := (splitEquiv p).map_zero
  have hmap := hsplit.map_nhds_eq 0
  rw [h0, nhds_prod_eq, nhds_discrete (α := ℕ →₀ ZMod p), nhds_pi] at hmap
  simp only [Pi.zero_apply] at hmap
  refine ⟨fun s ↦ ?_⟩
  constructor
  · intro hs
    have hs' : s ∈ Filter.map hsplit.symm (pure 0 ×ˢ Filter.pi fun _ ↦ 𝓝 0) := by
      rw [← hmap, Filter.map_map]
      simpa using hs
    rw [Filter.mem_map, Filter.mem_prod_iff] at hs'
    obtain ⟨A, hA, B, hB, hAB⟩ := hs'
    rw [Filter.mem_pure] at hA
    rw [Filter.mem_pi'] at hB
    obtain ⟨I, t, ht, hIB⟩ := hB
    let N : ℕ := I.sup id
    have hN : ∀ i ∈ I, i ≤ N := fun i hi ↦ Finset.le_sup (f := id) hi
    have hsub : (openSubgroup p (N + 1) : Set (VilenkinGroup p)) ⊆ s := by
      intro x hx
      have hmem : hsplit x ∈ A ×ˢ B := by
        refine ⟨?_, ?_⟩
        · have hx1 : (hsplit x).1 = 0 := by
            ext n; exact hx (-(n : ℤ)) (by omega)
          simpa [hx1] using hA
        · refine hIB fun i hi ↦ ?_
          have hiN : i ≤ N := hN i hi
          have hxi : (hsplit x).2 i = 0 := hx ((i : ℤ) + 1) (by omega)
          simpa [hxi] using mem_of_mem_nhds (ht i)
      simpa [hsplit.symm_apply_apply] using hAB hmem
    exact ⟨(N : ℤ) + 1, trivial, hsub⟩
  · rintro ⟨l, -, hl⟩
    exact Filter.mem_of_superset ((openSubgroup p l).isOpen.mem_nhds (zero_mem _)) hl

/-- Neighborhood basis at any point `x : VilenkinGroup p`: `{x +ᵥ U_l}_{l ∈ ℤ}`. -/
theorem nhds_hasBasis_openSubgroup (x : VilenkinGroup p) :
    (𝓝 x).HasBasis (fun _ : ℤ ↦ True)
      (fun l ↦ x +ᵥ (openSubgroup p l : Set (VilenkinGroup p))) := by
  have h := (nhds_zero_hasBasis_openSubgroup p).map (fun y ↦ x + y)
  have hnhds : Filter.map (fun y : VilenkinGroup p ↦ x + y) (𝓝 0) = 𝓝 x := by
    simp
  rw [hnhds] at h
  exact h

variable [NeZero p]

instance instT2Space : T2Space (VilenkinGroup p) :=
  (splitHomeomorphAux p).symm.t2Space

instance instSecondCountableTopology : SecondCountableTopology (VilenkinGroup p) := by
  have _ : SecondCountableTopology (ℕ →₀ ZMod p) :=
    TopologicalSpace.secondCountableTopology_of_countable_cover
      (U := fun f : ℕ →₀ ZMod p ↦ ({f} : Set (ℕ →₀ ZMod p)))
      (fun _ ↦ isOpen_discrete _) (iUnion_of_singleton _)
  exact (splitHomeomorphAux p).secondCountableTopology

/-- The compact open subgroup `U = U_0` is algebraically isomorphic to `ℕ → ZMod p`. -/
@[expose] noncomputable def compactSubgroupEquiv : compactSubgroup p ≃+ (ℕ → ZMod p) where
  toFun u n := u.1.coord ((n : ℤ) + 1)
  invFun f := ⟨(splitEquiv p).symm (0, f), by
    intro j hj; simp [splitEquiv_symm_coord_nonpos p _ hj]⟩
  left_inv u := by
    ext j
    by_cases hj : j ≤ 0
    · simp [u.2 j hj, splitEquiv_symm_coord_nonpos p _ hj]
    · have hjpos : 0 < j := not_le.mp hj
      have h1 : ((j - 1).toNat : ℤ) + 1 = j := by
        have := Int.toNat_of_nonneg (show 0 ≤ j - 1 by omega); omega
      rw [splitEquiv_symm_coord_pos p _ hjpos]
      change u.1.coord (((j - 1).toNat : ℤ) + 1) = u.1.coord j
      rw [h1]
  right_inv f := by
    ext n; simp [splitEquiv_symm_coord_pos p _ (by omega : (0 : ℤ) < (n : ℤ) + 1)]
  map_add' _ _ := rfl

omit [NeZero p] in
@[simp, grind =]
theorem compactSubgroupEquiv_apply (u : compactSubgroup p) (n : ℕ) :
    compactSubgroupEquiv p u n = u.1.coord ((n : ℤ) + 1) := rfl

/-- Homeomorphism between `compactSubgroup p` and the compact product group `ℕ → ZMod p`. -/
noncomputable def compactSubgroupHomeomorph : compactSubgroup p ≃ₜ (ℕ → ZMod p) where
  toEquiv := (compactSubgroupEquiv p).toEquiv
  continuous_toFun := continuous_pi fun n ↦
    (continuous_evalHom p ((n : ℤ) + 1)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hcomp : (fun f : ℕ → ZMod p ↦ (splitEquiv p).symm (0, f)) =
        (splitHomeomorphAux p).symm ∘ (fun f : ℕ → ZMod p ↦ ((0 : ℕ →₀ ZMod p), f)) := rfl
    rw [hcomp]
    exact (splitHomeomorphAux p).symm.continuous.comp (continuous_const.prodMk continuous_id)

instance instCompactSpaceCompactSubgroup : CompactSpace (compactSubgroup p) :=
  (compactSubgroupHomeomorph p).symm.compactSpace

/-- The compact open subgroup `U = U_0` is compact as a subset of `VilenkinGroup p`. -/
theorem isCompact_compactSubgroup : IsCompact (compactSubgroup p : Set (VilenkinGroup p)) := by
  have hrange : (compactSubgroup p : Set (VilenkinGroup p)) =
      Set.range ((↑) : compactSubgroup p → VilenkinGroup p) :=
    Subtype.range_coe.symm
  rw [hrange]
  exact isCompact_range continuous_subtype_val

instance instDiscreteTopologyDiscreteSubgroup : DiscreteTopology (discreteSubgroup p) := by
  refine discreteTopology_of_isOpen_singleton_zero ?_
  have heq : ({(0 : discreteSubgroup p)} : Set (discreteSubgroup p)) =
      ((↑) : discreteSubgroup p → VilenkinGroup p) ⁻¹'
        (compactSubgroup p : Set (VilenkinGroup p)) := by
    ext ⟨h, hh⟩
    simp only [mem_singleton_iff, mem_preimage, SetLike.mem_coe, mem_compactSubgroup_iff,
      Subtype.ext_iff, ZeroMemClass.coe_zero]
    constructor
    · rintro rfl j _; rfl
    · intro h0
      ext j
      by_cases hj : j ≤ 0
      · exact h0 j hj
      · exact hh j (not_le.mp hj)
  rw [heq]
  exact (compactSubgroup p).isOpen.preimage continuous_subtype_val

instance instCountableDiscreteSubgroup : Countable (discreteSubgroup p) := by
  have hinj : Function.Injective (fun h : discreteSubgroup p ↦ (splitEquiv p h.1).1) := by
    intro h₁ h₂ h
    ext j
    by_cases hj : j ≤ 0
    · have h0 := DFunLike.congr_fun h (-j).toNat
      simp only [splitEquiv_apply_fst] at h0
      have h1 : (-((-j).toNat : ℤ)) = j := by
        have := Int.toNat_of_nonneg (show 0 ≤ -j by omega); omega
      rwa [h1] at h0
    · rw [h₁.2 j (not_le.mp hj), h₂.2 j (not_le.mp hj)]
  exact hinj.countable

/-- The topological additive isomorphism
`VilenkinGroup p ≃ₜ+ (discreteSubgroup p × compactSubgroup p)`. -/
@[expose] noncomputable def internalSplitContinuousAddEquiv :
    VilenkinGroup p ≃ₜ+ (discreteSubgroup p × compactSubgroup p) where
  toFun x :=
    (⟨(splitEquiv p).symm ((splitEquiv p x).1, 0), fun j hj ↦ by
        simp [splitEquiv_symm_coord_pos p _ hj]⟩,
     ⟨(splitEquiv p).symm (0, (splitEquiv p x).2), fun j hj ↦ by
        simp [splitEquiv_symm_coord_nonpos p _ hj]⟩)
  invFun q := q.1.1 + q.2.1
  left_inv x := by
    apply (splitEquiv p).injective
    rw [map_add, (splitEquiv p).apply_symm_apply, (splitEquiv p).apply_symm_apply]
    ext n <;> simp
  right_inv q := by
    rcases q with ⟨⟨h, hh⟩, ⟨u, hu⟩⟩
    ext j
    · by_cases hj : j ≤ 0
      · simp [hj, hu j hj]
      · have hjpos := not_le.mp hj
        simp [hjpos, hh j hjpos]
    · by_cases hj : j ≤ 0
      · simp [hj, hu j hj]
      · have hjpos := not_le.mp hj
        simp [hjpos, hh j hjpos]
  map_add' x y := by
    ext j
    · by_cases hj : j ≤ 0
      · simp [hj]
      · simp [not_le.mp hj]
    · by_cases hj : j ≤ 0
      · simp [hj]
      · simp [not_le.mp hj]
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      have heq : (fun x : VilenkinGroup p ↦ (splitEquiv p).symm ((splitEquiv p x).1, 0)) =
          (splitHomeomorphAux p).symm ∘ (fun f : ℕ →₀ ZMod p ↦ (f, 0)) ∘
            Prod.fst ∘ (splitHomeomorphAux p) := rfl
      rw [heq]
      exact (splitHomeomorphAux p).symm.continuous.comp
        (continuous_of_discreteTopology.comp
          (continuous_fst.comp (splitHomeomorphAux p).continuous))
    · refine Continuous.subtype_mk ?_ _
      have heq : (fun x : VilenkinGroup p ↦ (splitEquiv p).symm (0, (splitEquiv p x).2)) =
          (splitHomeomorphAux p).symm ∘ (fun u : ℕ → ZMod p ↦ (0, u)) ∘
            Prod.snd ∘ (splitHomeomorphAux p) := rfl
      rw [heq]
      exact (splitHomeomorphAux p).symm.continuous.comp
        ((continuous_const.prodMk continuous_id).comp
          (continuous_snd.comp (splitHomeomorphAux p).continuous))
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)

omit [NeZero p] in
@[simp]
theorem internalSplitContinuousAddEquiv_symm_apply
    (q : discreteSubgroup p × compactSubgroup p) :
    (internalSplitContinuousAddEquiv p).symm q = q.1.1 + q.2.1 := rfl

omit [NeZero p] in
@[simp]
theorem internalSplitContinuousAddEquiv_apply_add (h : discreteSubgroup p)
    (u : compactSubgroup p) :
    internalSplitContinuousAddEquiv p (h.1 + u.1) = (h, u) :=
  (internalSplitContinuousAddEquiv p).apply_symm_apply (h, u)

omit [NeZero p] in
/-- Unique decomposition `x = h + u` with `h ∈ discreteSubgroup p` and `u ∈ compactSubgroup p`. -/
theorem exists_unique_split (x : VilenkinGroup p) :
    ∃! q : discreteSubgroup p × compactSubgroup p, x = q.1.1 + q.2.1 :=
  ⟨internalSplitContinuousAddEquiv p x,
    ((internalSplitContinuousAddEquiv p).left_inv x).symm,
    fun q hq ↦ by
      have hsub := congrArg (internalSplitContinuousAddEquiv p) hq
      change (internalSplitContinuousAddEquiv p) x =
          (internalSplitContinuousAddEquiv p) ((internalSplitContinuousAddEquiv p).symm q) at hsub
      rw [(internalSplitContinuousAddEquiv p).apply_symm_apply] at hsub
      exact hsub.symm⟩

omit [NeZero p] in
/-- Disjoint coset partition: `VilenkinGroup p` is covered by the pairwise disjoint translates
`h +ᵥ compactSubgroup p` as `h` varies over `discreteSubgroup p`. -/
theorem pairwise_disjoint_vadd_compactSubgroup :
    Pairwise fun h₁ h₂ : discreteSubgroup p ↦
      Disjoint (h₁.1 +ᵥ (compactSubgroup p : Set (VilenkinGroup p)))
        (h₂.1 +ᵥ (compactSubgroup p : Set (VilenkinGroup p))) := by
  intro h₁ h₂ hne
  rw [Set.disjoint_left]
  rintro x ⟨u₁, hu₁, hux₁⟩ ⟨u₂, hu₂, hux₂⟩
  have hux : h₁.1 + u₁ = h₂.1 + u₂ := hux₁.trans hux₂.symm
  have hdiff : h₁.1 - h₂.1 = u₂ - u₁ :=
    sub_eq_sub_iff_add_eq_add.mpr (hux.trans (add_comm h₂.1 u₂))
  apply hne
  ext j
  by_cases hj : j ≤ 0
  · have hmem : u₂ - u₁ ∈ compactSubgroup p := (compactSubgroup p).sub_mem hu₂ hu₁
    have h0 : (h₁.1 - h₂.1).coord j = 0 := by rw [hdiff]; exact hmem j hj
    exact sub_eq_zero.mp h0
  · have hjpos := not_le.mp hj
    rw [h₁.2 j hjpos, h₂.2 j hjpos]

omit [NeZero p] in
/-- Covering of `VilenkinGroup p` by `H`-cosets of `compactSubgroup p`. -/
theorem iUnion_vadd_compactSubgroup :
    (⋃ h : discreteSubgroup p, h.1 +ᵥ (compactSubgroup p : Set (VilenkinGroup p))) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_vadd_set, SetLike.mem_coe, mem_univ, iff_true]
  obtain ⟨⟨h, u⟩, rfl, -⟩ := exists_unique_split p x
  exact ⟨h, u.1, u.2, by simp⟩

end Topology

section ShiftAndBaseP

variable (p : ℕ)

/-- Integer power `A^n` of the bilateral shift automorphism `(A^n x)_j = x_{j + n}` on
`VilenkinGroup p`. -/
@[expose] def shiftZPow (n : ℤ) : VilenkinGroup p ≃+ VilenkinGroup p where
  toFun x := ⟨fun j ↦ x.coord (j + n), by
    obtain ⟨k, hk⟩ := x.eventually_zero
    exact ⟨k - n, fun j hj ↦ hk (j + n) (by omega)⟩⟩
  invFun x := ⟨fun j ↦ x.coord (j - n), by
    obtain ⟨k, hk⟩ := x.eventually_zero
    exact ⟨k + n, fun j hj ↦ hk (j - n) (by omega)⟩⟩
  left_inv x := by ext j; simp
  right_inv x := by ext j; simp
  map_add' x y := by ext j; simp

@[simp, grind =]
theorem shiftZPow_coord (n : ℤ) (x : VilenkinGroup p) (j : ℤ) :
    (shiftZPow p n x).coord j = x.coord (j + n) := rfl

@[simp, grind =]
theorem shiftZPow_symm_eq (n : ℤ) : (shiftZPow p n).symm = shiftZPow p (-n) := by
  ext x j
  change x.coord (j - n) = x.coord (j + -n)
  rw [sub_eq_add_neg]

@[simp]
theorem shiftZPow_zero : shiftZPow p 0 = AddEquiv.refl (VilenkinGroup p) := by
  ext x j; simp

/-- Composition law `A^(m + n) = A^m ∘ A^n` for `shiftZPow`. -/
theorem shiftZPow_add (m n : ℤ) (x : VilenkinGroup p) :
    shiftZPow p (m + n) x = shiftZPow p m (shiftZPow p n x) := by
  ext j; simp [add_assoc]

/-- Continuity of the integer shift automorphism `shiftZPow p n`. -/
theorem continuous_shiftZPow (n : ℤ) : Continuous (shiftZPow p n) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  rw [ContinuousAt]
  refine (nhds_hasBasis_openSubgroup p (shiftZPow p n x)).tendsto_right_iff.mpr fun l _ ↦ ?_
  have hmem := (nhds_hasBasis_openSubgroup p x).mem_iff.mpr ⟨l + n, trivial, Subset.rfl⟩
  refine Filter.mem_of_superset hmem ?_
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨shiftZPow p n u, fun j hj ↦ hu (j + n) (by omega), ?_⟩
  simp [map_add]

/-- The bilateral shift `A` as a topological additive automorphism
`VilenkinGroup p ≃ₜ+ VilenkinGroup p`. -/
@[expose] def shiftAut : VilenkinGroup p ≃ₜ+ VilenkinGroup p where
  toAddEquiv := shiftZPow p 1
  continuous_toFun := continuous_shiftZPow p 1
  continuous_invFun := by
    change Continuous (shiftZPow p 1).symm
    rw [shiftZPow_symm_eq]
    exact continuous_shiftZPow p (-1)

@[simp, grind =]
theorem shiftAut_coord (x : VilenkinGroup p) (j : ℤ) :
    (shiftAut p x).coord j = x.coord (j + 1) := rfl

@[simp, grind =]
theorem shiftAut_symm_coord (x : VilenkinGroup p) (j : ℤ) :
    ((shiftAut p).symm x).coord j = x.coord (j - 1) := rfl

/-- Integer shift `A^n` bundled as a topological additive automorphism
`VilenkinGroup p ≃ₜ+ VilenkinGroup p`. -/
@[expose] def shiftZPowContinuousAddEquiv (n : ℤ) : VilenkinGroup p ≃ₜ+ VilenkinGroup p where
  toAddEquiv := shiftZPow p n
  continuous_toFun := continuous_shiftZPow p n
  continuous_invFun := by
    change Continuous (shiftZPow p n).symm
    rw [shiftZPow_symm_eq]
    exact continuous_shiftZPow p (-n)

@[simp, grind =]
theorem shiftZPowContinuousAddEquiv_apply (n : ℤ) (x : VilenkinGroup p) :
    shiftZPowContinuousAddEquiv p n x = shiftZPow p n x := rfl

@[simp]
theorem shiftZPowContinuousAddEquiv_coe (n : ℤ) :
    (shiftZPowContinuousAddEquiv p n : VilenkinGroup p ≃+ VilenkinGroup p) =
      shiftZPow p n := rfl

@[simp, grind =]
theorem shiftZPowContinuousAddEquiv_symm (n : ℤ) :
    (shiftZPowContinuousAddEquiv p n).symm = shiftZPowContinuousAddEquiv p (-n) := by
  ext x j
  change x.coord (j - n) = x.coord (j + -n)
  rw [sub_eq_add_neg]

/-- Membership of a shifted element `shiftZPow p n x` in `openSubgroup p l`. -/
theorem shiftZPow_mem_openSubgroup_iff (n l : ℤ) (x : VilenkinGroup p) :
    shiftZPow p n x ∈ openSubgroup p l ↔ x ∈ openSubgroup p (l + n) := by
  simp only [mem_openSubgroup_iff, shiftZPow_coord]
  exact ⟨fun h j hj ↦ by simpa using h (j - n) (by omega),
    fun h j hj ↦ h (j + n) (by omega)⟩

/-- Image of `openSubgroup p l` under `shiftZPow p n` is `openSubgroup p (l - n)`. -/
theorem shiftZPow_image_openSubgroup (n l : ℤ) :
    shiftZPow p n '' (openSubgroup p l : Set (VilenkinGroup p)) =
      (openSubgroup p (l - n) : Set (VilenkinGroup p)) := by
  ext y
  simp only [mem_image, SetLike.mem_coe, mem_openSubgroup_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ j hj
    rw [shiftZPow_coord]
    exact hx (j + n) (by omega)
  · intro hy
    refine ⟨shiftZPow p (-n) y, fun j hj ↦ ?_, by rw [← shiftZPow_add]; simp⟩
    rw [shiftZPow_coord]
    exact hy (j + (-n)) (by omega)

/-- Every filtration subgroup `openSubgroup p l` is compact in `VilenkinGroup p`. -/
theorem isCompact_openSubgroup [NeZero p] (l : ℤ) :
    IsCompact (openSubgroup p l : Set (VilenkinGroup p)) := by
  have heq : (openSubgroup p l : Set (VilenkinGroup p)) =
      shiftZPow p (-l) '' (compactSubgroup p : Set (VilenkinGroup p)) := by
    rw [compactSubgroup_eq_openSubgroup, shiftZPow_image_openSubgroup p (-l) 0]
    simp
  rw [heq]
  exact (isCompact_compactSubgroup p).image (continuous_shiftZPow p (-l))

instance instLocallyCompactSpace [NeZero p] : LocallyCompactSpace (VilenkinGroup p) := by
  refine LocallyCompactSpace.of_hasBasis (nhds_hasBasis_openSubgroup p) fun x l _ ↦ ?_
  exact (isCompact_openSubgroup p l).vadd x

instance instSigmaCompactSpace [NeZero p] : SigmaCompactSpace (VilenkinGroup p) :=
  inferInstance

noncomputable instance instMeasurableSpace : MeasurableSpace (VilenkinGroup p) :=
  borel (VilenkinGroup p)

instance instBorelSpace : BorelSpace (VilenkinGroup p) := ⟨rfl⟩

variable [Fact (1 < p)]

private lemma one_lt_p : 1 < p := Fact.out

private lemma neZero_p : NeZero p := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one (one_lt_p p))⟩

attribute [local instance] neZero_p

private lemma pow_gt_self (α : ℕ) : α < p ^ (α + 1) := by
  have hp : 2 ≤ p := one_lt_p p
  calc α < 2 ^ α := Nat.lt_two_pow_self
    _ ≤ p ^ α := Nat.pow_le_pow_left hp α
    _ < p ^ α * p := lt_mul_of_one_lt_right (pow_pos (by omega) α) (one_lt_p p)
    _ = p ^ (α + 1) := (pow_succ p α).symm

/-- Canonical base-`p` enumeration element `h_[α]` in `discreteSubgroup p` for `α : ℕ`. -/
@[expose] def discreteOfNat (α : ℕ) : discreteSubgroup p where
  val :=
    { coord := fun j ↦ if j ≤ 0 then ((α / p ^ (-j).toNat : ℕ) : ZMod p) else 0
      eventually_zero := ⟨-(α + 1 : ℤ), fun j hj ↦ by
        have hj0 : j ≤ 0 := by omega
        have hlt : α + 1 ≤ (-j).toNat := by omega
        have hltp : α < p ^ (-j).toNat :=
          (pow_gt_self p α).trans_le (Nat.pow_le_pow_right (by linarith [one_lt_p p]) hlt)
        simp [hj0, Nat.div_eq_of_lt hltp]⟩ }
  property j hj := by simp [not_le.mpr hj]

@[simp, grind =]
theorem discreteOfNat_coord_nonpos (α : ℕ) {j : ℤ} (hj : j ≤ 0) :
    (discreteOfNat p α).1.coord j = ((α / p ^ (-j).toNat : ℕ) : ZMod p) := by
  simp [discreteOfNat, hj]

@[simp, grind =]
theorem discreteOfNat_coord_pos (α : ℕ) {j : ℤ} (hj : 0 < j) :
    (discreteOfNat p α).1.coord j = 0 := by
  simp [discreteOfNat, not_le.mpr hj]

@[simp]
theorem discreteOfNat_zero : discreteOfNat p 0 = 0 := by
  ext j
  by_cases hj : j ≤ 0
  · simp [hj]
  · simp [not_le.mp hj]

/-- The inverse map `discreteSubgroup p → ℕ` reading base-`p` digits of `h ∈ discreteSubgroup p`. -/
@[expose] noncomputable def discreteToNat (h : discreteSubgroup p) : ℕ :=
  (splitEquiv p h.1).1.sum fun m v ↦ v.val * p ^ m

private lemma sum_div_pow_mod_mul_pow (p : ℕ) (hp : 1 < p) :
    ∀ N α : ℕ, α < p ^ N → ∑ m ∈ Finset.range N, ((α / p ^ m) % p) * p ^ m = α := by
  intro N
  induction N with
  | zero =>
    intro α hα
    simp only [pow_zero, Nat.lt_one_iff] at hα
    simp [hα]
  | succ k ih =>
    intro α hα
    rw [Finset.sum_range_succ']
    have hdiv_lt : α / p < p ^ k := (Nat.div_lt_iff_lt_mul (lt_trans Nat.zero_lt_one hp)).mpr
      (by rw [pow_succ] at hα; exact hα)
    have hih := ih (α / p) hdiv_lt
    have hdiv_eq : ∑ x ∈ Finset.range k, (α / p ^ (x + 1) % p) * p ^ (x + 1) =
        p * ∑ x ∈ Finset.range k, ((α / p) / p ^ x % p) * p ^ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Nat.div_div_eq_div_mul, pow_succ', mul_comm p (p ^ x)]
      ring
    simp only [pow_zero, Nat.div_one, mul_one]
    rw [hdiv_eq, hih]
    exact Nat.div_add_mod α p

private lemma sum_finsupp_div_pow_mod (p : ℕ) (hp : 1 < p) (f : ℕ →₀ ZMod p) (m : ℕ) :
    ((f.sum fun k v ↦ v.val * p ^ k) / p ^ m) % p = (f m).val := by
  have hp0 : 0 < p := lt_trans Nat.zero_lt_one hp
  have _ : NeZero p := ⟨Nat.ne_of_gt hp0⟩
  let N := max (f.support.sup id + 1) (m + 1)
  have hmN : m < N := lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _)
  have hsum : (f.sum fun k v ↦ v.val * p ^ k) = ∑ k ∈ Finset.range N, (f k).val * p ^ k := by
    rw [Finsupp.sum]
    refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr ?_) (fun k _ hk ↦ ?_)
    · exact lt_of_le_of_lt (Finset.le_sup (f := id) hk)
        (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
    · simp [Finsupp.notMem_support_iff.mp hk]
  rw [hsum]
  have hsplit1 := (Finset.sum_range_add (fun k ↦ (f k).val * p ^ k) m (N - m)).symm
  rw [Nat.add_sub_cancel' hmN.le] at hsplit1
  have hreidx : ∑ x ∈ Finset.range (N - m), (f (m + x)).val * p ^ (m + x) =
      (f m).val * p ^ m +
        p ^ (m + 1) * ∑ k ∈ Finset.range (N - (m + 1)), (f (k + (m + 1))).val * p ^ k := by
    conv_lhs => rw [show N - m = (N - (m + 1)) + 1 by omega, Finset.sum_range_succ']
    rw [add_comm, add_zero, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show m + (k + 1) = k + (m + 1) by omega, pow_add]
    ring
  have hsplit : ∑ k ∈ Finset.range N, (f k).val * p ^ k =
      (∑ k ∈ Finset.range m, (f k).val * p ^ k) +
      ((f m).val * p ^ m +
        p ^ (m + 1) * ∑ k ∈ Finset.range (N - (m + 1)), (f (k + (m + 1))).val * p ^ k) :=
    hsplit1.symm.trans (congrArg _ hreidx)
  have hlow_lt : ∀ r : ℕ, ∑ k ∈ Finset.range r, (f k).val * p ^ k < p ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [Finset.sum_range_succ]
      have hvr : (f r).val ≤ p - 1 := Nat.le_pred_of_lt (ZMod.val_lt (f r))
      calc (∑ k ∈ Finset.range r, (f k).val * p ^ k) + (f r).val * p ^ r
          < p ^ r + (p - 1) * p ^ r :=
            Nat.add_lt_add_of_lt_of_le ihr (Nat.mul_le_mul_right _ hvr)
        _ = (1 + (p - 1)) * p ^ r := by ring
        _ = p * p ^ r := by rw [Nat.add_sub_cancel' hp0]
        _ = p ^ (r + 1) := (pow_succ' p r).symm
  rw [hsplit]
  have hmul :
      (f m).val * p ^ m +
        p ^ (m + 1) * ∑ k ∈ Finset.range (N - (m + 1)), (f (k + (m + 1))).val * p ^ k =
      ((f m).val + p * ∑ k ∈ Finset.range (N - (m + 1)), (f (k + (m + 1))).val * p ^ k) *
        p ^ m := by
    rw [pow_succ', mul_assoc]; ring
  have hquot :
      ((∑ k ∈ Finset.range m, (f k).val * p ^ k) +
        ((f m).val * p ^ m +
          p ^ (m + 1) * ∑ k ∈ Finset.range (N - (m + 1)), (f (k + (m + 1))).val * p ^ k)) /
        p ^ m =
      (f m).val + p * ∑ k ∈ Finset.range (N - (m + 1)), (f (k + (m + 1))).val * p ^ k := by
    rw [hmul, Nat.add_mul_div_right _ _ (pow_pos hp0 m), Nat.div_eq_of_lt (hlow_lt m), zero_add]
  rw [hquot, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt (f m))]

/-- Base-`p` equivalence `discreteSubgroup p ≃ ℕ` sending `h_[α]` to `α`. -/
@[expose] noncomputable def discreteNatEquiv : discreteSubgroup p ≃ ℕ where
  toFun := discreteToNat p
  invFun := discreteOfNat p
  left_inv h := by
    ext j
    by_cases hj : j ≤ 0
    · rw [discreteOfNat_coord_nonpos p _ hj]
      have hmod : ((discreteToNat p h / p ^ (-j).toNat) % p) =
          ((splitEquiv p h.1).1 (-j).toNat).val :=
        sum_finsupp_div_pow_mod p (one_lt_p p) (splitEquiv p h.1).1 (-j).toNat
      have hcast : (((discreteToNat p h / p ^ (-j).toNat : ℕ)) : ZMod p) =
          (splitEquiv p h.1).1 (-j).toNat := by
        rw [← ZMod.natCast_mod, hmod, ZMod.natCast_zmod_val]
      rw [hcast, splitEquiv_apply_fst]
      have h1 : (-((-j).toNat : ℤ)) = j := by
        have := Int.toNat_of_nonneg (show 0 ≤ -j by omega); omega
      rw [h1]
    · rw [discreteOfNat_coord_pos p _ (not_le.mp hj), h.2 j (not_le.mp hj)]
  right_inv α := by
    dsimp [discreteToNat]
    let N := α + 1
    have hlt : α < p ^ N := pow_gt_self p α
    let fα := (splitEquiv p (discreteOfNat p α).1).1
    have hfα_eq : ∀ m : ℕ, fα m = ((α / p ^ m : ℕ) : ZMod p) := fun m ↦ by
      dsimp [fα]
      rw [discreteOfNat_coord_nonpos p α (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg m)),
        Int.neg_neg, Int.toNat_natCast]
    have hfα : ∀ m : ℕ, (fα m).val = (α / p ^ m) % p := fun m ↦ by
      rw [hfα_eq m, ZMod.val_natCast]
    have hcongr : (fα.sum fun m v ↦ v.val * p ^ m) =
        ∑ m ∈ fα.support, ((α / p ^ m) % p) * p ^ m := by
      rw [Finsupp.sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [hfα m]
    have hsum : ∑ m ∈ fα.support, ((α / p ^ m) % p) * p ^ m =
        ∑ m ∈ Finset.range N, ((α / p ^ m) % p) * p ^ m := by
      refine Finset.sum_subset (fun m hm ↦ Finset.mem_range.mpr ?_) (fun m _ hns ↦ ?_)
      · by_contra hge
        have hdiv0 : α / p ^ m = 0 := Nat.div_eq_of_lt
          (hlt.trans_le (Nat.pow_le_pow_right (by linarith [one_lt_p p]) (not_lt.mp hge)))
        rw [Finsupp.mem_support_iff] at hm
        have hm' : fα m = 0 := by rw [hfα_eq m, hdiv0, Nat.cast_zero]
        exact hm hm'
      · rw [Finsupp.notMem_support_iff] at hns
        have hval0 : (fα m).val = 0 := by simp [hns]
        rw [hfα m] at hval0
        rw [hval0, zero_mul]
    rw [hcongr, hsum]
    exact sum_div_pow_mod_mul_pow p (one_lt_p p) N α hlt

@[simp]
theorem discreteNatEquiv_symm_apply (α : ℕ) :
    (discreteNatEquiv p).symm α = discreteOfNat p α := rfl

@[simp]
theorem discreteNatEquiv_discreteOfNat (α : ℕ) :
    discreteNatEquiv p (discreteOfNat p α) = α :=
  (discreteNatEquiv p).right_inv α

omit [Fact (1 < p)] in
/-- The base-`p` real valuation map
`λ(x) = ∑' j : ℤ, (x.coord j).val * p^(-j)` on `VilenkinGroup p`. -/
@[expose] noncomputable def basePVal (x : VilenkinGroup p) : ℝ :=
  ∑' j : ℤ, ((x.coord j).val : ℝ) * (p : ℝ) ^ (-j)

omit [Fact (1 < p)] in
/-- Definitional equation for `VilenkinGroup.basePVal`. -/
theorem basePVal_def (x : VilenkinGroup p) :
    basePVal p x = ∑' j : ℤ, ((x.coord j).val : ℝ) * (p : ℝ) ^ (-j) := rfl

/-- Summability of the defining series of `VilenkinGroup.basePVal`. -/
theorem summable_basePVal (x : VilenkinGroup p) :
    Summable fun j : ℤ ↦ ((x.coord j).val : ℝ) * (p : ℝ) ^ (-j) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (neZero_p p).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast one_lt_p p
  have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hgeom : Summable fun n : ℕ ↦ ((p : ℝ) - 1) * ((p : ℝ)⁻¹) ^ n :=
    (summable_geometric_of_lt_one (by positivity) hinv_lt).mul_left _
  have hpos : Summable fun n : ℕ ↦ ((x.coord (n : ℤ)).val : ℝ) * (p : ℝ) ^ (-(n : ℤ)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by
      exact mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg hp0.le _)) (fun n ↦ ?_) hgeom
    have hval : ((x.coord (n : ℤ)).val : ℝ) ≤ (p : ℝ) - 1 := by
      have := Nat.le_pred_of_lt (ZMod.val_lt (x.coord (n : ℤ)))
      have hp1n : 1 ≤ p := Nat.le_of_lt (one_lt_p p)
      exact_mod_cast this
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact mul_le_mul_of_nonneg_right hval (by positivity)
  obtain ⟨k, hk⟩ := x.eventually_zero
  have hneg : Summable fun n : ℕ ↦
      ((x.coord (-(n : ℤ))).val : ℝ) * (p : ℝ) ^ (-(-(n : ℤ))) := by
    refine summable_of_ne_finset_zero (s := Finset.range (Int.toNat (1 - k))) fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    have hlt : -(n : ℤ) < k := by omega
    rw [hk _ hlt]; simp
  exact (summable_int_iff_summable_nat_and_neg).mpr ⟨hpos, hneg⟩

/-- Scaling identity `λ(A x) = p * λ(x)` under the shift automorphism `A`. -/
theorem basePVal_shiftAut (x : VilenkinGroup p) :
    basePVal p (shiftAut p x) = (p : ℝ) * basePVal p x := by
  rw [basePVal_def, basePVal_def, ← tsum_mul_left]
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq
    (fun j ↦ (p : ℝ) * (((x.coord j).val : ℝ) * (p : ℝ) ^ (-j)))]
  refine tsum_congr fun j ↦ ?_
  simp only [Equiv.coe_addRight, shiftAut_coord]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (neZero_p p).ne
  rw [add_comm j 1, show -(1 + j) = -j + -1 by omega, zpow_add₀ hp0, zpow_neg_one]
  field_simp [hp0]

/-- `basePVal` sends the canonical discrete representative `h_[α]` to `(α : ℝ)`. -/
theorem basePVal_discreteOfNat (α : ℕ) :
    basePVal p (discreteOfNat p α).1 = (α : ℝ) := by
  have hpos : ∀ j : ℤ, 0 < j →
      (((discreteOfNat p α).1.coord j).val : ℝ) * (p : ℝ) ^ (-j) = 0 := by
    intro j hj; simp [discreteOfNat_coord_pos p α hj]
  have hsupp : ∀ j : ℤ, j ∉ (Finset.image (fun n : ℕ ↦ -(n : ℤ))
      ((splitEquiv p (discreteOfNat p α).1).1.support)) →
      (((discreteOfNat p α).1.coord j).val : ℝ) * (p : ℝ) ^ (-j) = 0 := by
    intro j hj
    by_cases hj0 : j ≤ 0
    · have hnm : (-j).toNat ∉ (splitEquiv p (discreteOfNat p α).1).1.support := by
        intro hm; apply hj; rw [Finset.mem_image]
        have h1 : (-((-j).toNat : ℤ)) = j := by
          have := Int.toNat_of_nonneg (show 0 ≤ -j by omega); omega
        exact ⟨(-j).toNat, hm, h1⟩
      rw [Finsupp.notMem_support_iff, splitEquiv_apply_fst] at hnm
      have h1 : (-((-j).toNat : ℤ)) = j := by
        have := Int.toNat_of_nonneg (show 0 ≤ -j by omega); omega
      rw [h1] at hnm
      simp [hnm]
    · exact hpos j (not_le.mp hj0)
  rw [basePVal_def, tsum_eq_sum hsupp, Finset.sum_image]
  · have hnat : ((∑ m ∈ (splitEquiv p (discreteOfNat p α).1).1.support,
        (((discreteOfNat p α).1.coord (-(m : ℤ))).val : ℝ) * (p : ℝ) ^ (-(-(m : ℤ))))) =
        ((discreteToNat p (discreteOfNat p α) : ℕ) : ℝ) := by
      rw [discreteToNat, Finsupp.sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [zpow_natCast]
    rw [hnat]
    exact_mod_cast discreteNatEquiv_discreteOfNat p α
  · intro m₁ _ m₂ _ h; exact Int.ofNat.inj (neg_inj.mp h)

/-- Shifted-scaled compact open cells `U_{n, α} = A^{-n}(h_[α]) +ᵥ A^{-n}(U)` for `n, α : ℕ`. -/
@[expose] noncomputable def cellSet (n α : ℕ) : Set (VilenkinGroup p) :=
  shiftZPow p (-(n : ℤ)) (discreteOfNat p α).1 +ᵥ
    (shiftZPow p (-(n : ℤ)) '' (compactSubgroup p : Set (VilenkinGroup p)))

/-- Definitional equation for `VilenkinGroup.cellSet`. -/
theorem cellSet_def (n α : ℕ) :
    cellSet p n α =
      shiftZPow p (-(n : ℤ)) (discreteOfNat p α).1 +ᵥ
        (shiftZPow p (-(n : ℤ)) '' (compactSubgroup p : Set (VilenkinGroup p))) := rfl

/-- Coset identity `U_{n, α} = A^{-n}(h_[α]) +ᵥ U_n`. -/
theorem cellSet_eq_vadd_openSubgroup (n α : ℕ) :
    cellSet p n α =
      shiftZPow p (-(n : ℤ)) (discreteOfNat p α).1 +ᵥ
        (openSubgroup p n : Set (VilenkinGroup p)) := by
  rw [cellSet_def, compactSubgroup_eq_openSubgroup, shiftZPow_image_openSubgroup, sub_neg_eq_add,
    zero_add]

/-- Each cell `cellSet p n α` is open in `VilenkinGroup p`. -/
theorem isOpen_cellSet (n α : ℕ) : IsOpen (cellSet p n α) := by
  rw [cellSet_eq_vadd_openSubgroup]
  exact (openSubgroup p (n : ℤ)).isOpen.vadd _

/-- Each cell `cellSet p n α` is compact in `VilenkinGroup p`. -/
theorem isCompact_cellSet (n α : ℕ) : IsCompact (cellSet p n α) := by
  rw [cellSet_eq_vadd_openSubgroup]
  exact (isCompact_openSubgroup p (n : ℤ)).vadd _

end ShiftAndBaseP

end VilenkinGroup

end PaperLib
