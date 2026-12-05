module

public import PaperLib.GroupTheory.MarkedGroup.Basic
public import Mathlib.GroupTheory.Coprod.Basic

/-!
# Marked Group Operations Across Arities and Non-Finitely-Presented Marked Groups

This module constructs the disjoint-union poset `LimitGroup.SigmaMarkedGroup` across all finite
generating arities together with its arity-preserving residual closure operator
`LimitGroup.SigmaMarkedGroup.resSigmaMarkedGroup`, develops block free-group projections and
inclusions (`FreeGroup.projLeft`, `FreeGroup.projRight`, `FreeGroup.blockInl`,
`FreeGroup.blockInr`) and the marked direct product (`LimitGroup.MarkedGroup.directProd`) and
marked free product (`LimitGroup.MarkedGroup.freeProd`) with their carrier isomorphisms and
factor-recovery pullbacks, and constructs the shifted transposition `2`-marked group
`LimitGroup.MarkedGroup.shiftLimitMarkedGroup` witnessing a nontrivial non-finitely-presented
marked group.

## Main declarations

- `LimitGroup.SigmaMarkedGroup`, `LimitGroup.SigmaMarkedGroup.equivSigma`,
  `LimitGroup.SigmaMarkedGroup.QuotientLe`, `LimitGroup.SigmaMarkedGroup.instPartialOrder`,
  `LimitGroup.SigmaMarkedGroup.ofMarkedGroupOrderEmbedding`,
  `LimitGroup.SigmaMarkedGroup.resSigmaMarkedGroup`: disjoint-union poset of marked groups across
  finite arities, fiber order embeddings, and arity-indexed residual closure.
- `FreeGroup.projLeft`, `FreeGroup.projRight`, `FreeGroup.blockInl`, `FreeGroup.blockInr`:
  block projections and inclusions between `FreeGroup (Fin k)`, `FreeGroup (Fin m)`, and
  `FreeGroup (Fin (k + m))`.
- `LimitGroup.MarkedGroup.directProd`,
  `LimitGroup.MarkedGroup.directProdCarrierEquiv`,
  `LimitGroup.MarkedGroup.comap_blockInl_directProd`,
  `LimitGroup.MarkedGroup.comap_blockInr_directProd`,
  `LimitGroup.MarkedGroup.top_directProd_top_notMem_commTransitiveMarkings`: marked direct
  products, carrier isomorphism `(directProd G H).Carrier ≃* G.Carrier × H.Carrier`, factor
  recovery, and failure of commutative transitivity for `directProd (⊤ : MarkedGroup 2) ⊤`.
- `LimitGroup.MarkedGroup.freeProd`,
  `LimitGroup.MarkedGroup.freeProdCarrierEquiv`,
  `LimitGroup.MarkedGroup.comap_blockInl_freeProd`,
  `LimitGroup.MarkedGroup.comap_blockInr_freeProd`: marked free products, carrier
  isomorphism `(freeProd G H).Carrier ≃* Monoid.Coprod G.Carrier H.Carrier`, and factor recovery.
- `LimitGroup.MarkedGroup.shiftPermHom`,
  `LimitGroup.MarkedGroup.shiftTailSubgroup`,
  `LimitGroup.MarkedGroup.shiftLimitMarkedGroup`,
  `LimitGroup.MarkedGroup.nontrivial_carrier_shiftLimitMarkedGroup`,
  `LimitGroup.MarkedGroup.not_isFinitelyPresented_shiftLimitMarkedGroup`: shifted
  transposition representations in `Equiv.Perm ℤ` and a nontrivial non-finitely-presented
  `2`-marked group.
-/

public section

/-! ### 1. Disjoint-Union Poset `LimitGroup.SigmaMarkedGroup` and Arity-Indexed Residual Closure -/

namespace LimitGroup

/-- Bundled marked group of arbitrary finite generating arity, pairing `arity : ℕ` with a point
`marked : TauCeti.LimitGroup.MarkedGroup arity`. -/
@[ext]
structure SigmaMarkedGroup where
  /-- Generating arity of the marked group. -/
  arity : ℕ
  /-- Underlying `arity`-marked group. -/
  marked : TauCeti.LimitGroup.MarkedGroup arity

namespace SigmaMarkedGroup

open TauCeti.LimitGroup

section Poset

/-- Canonical equivalence between `SigmaMarkedGroup` and `(n : ℕ) × MarkedGroup n`. -/
def equivSigma : SigmaMarkedGroup ≃ (n : ℕ) × MarkedGroup n where
  toFun x := ⟨x.arity, x.marked⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `SigmaMarkedGroup.equivSigma`. -/
theorem equivSigma_def :
    equivSigma = ⟨fun x ↦ ⟨x.arity, x.marked⟩, fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by
  rfl

/-- Applying `SigmaMarkedGroup.equivSigma` to `x` gives the dependent pair `⟨x.arity, x.marked⟩`. -/
@[simp, grind =]
theorem equivSigma_apply (x : SigmaMarkedGroup) : x.equivSigma = ⟨x.arity, x.marked⟩ := by rfl

/-- Applying `SigmaMarkedGroup.equivSigma.symm` to `p` gives `⟨p.1, p.2⟩`. -/
@[simp, grind =]
theorem equivSigma_symm_apply (p : (n : ℕ) × MarkedGroup n) :
    equivSigma.symm p = ⟨p.1, p.2⟩ := by rfl

/-- Same-arity marked quotient dominance on `SigmaMarkedGroup`: `x` is a marked quotient of `y` of
the same generating arity. -/
def QuotientLe (x y : SigmaMarkedGroup) : Prop :=
  ∃ h : x.arity = y.arity, h ▸ x.marked ≤ y.marked

/-- Definitional unfolding of `SigmaMarkedGroup.QuotientLe`. -/
theorem quotientLe_def (x y : SigmaMarkedGroup) :
    QuotientLe x y = (∃ h : x.arity = y.arity, h ▸ x.marked ≤ y.marked) := by rfl

/-- Simp unfolding of `SigmaMarkedGroup.QuotientLe`. -/
@[simp, grind =]
theorem quotientLe_iff {x y : SigmaMarkedGroup} :
    QuotientLe x y ↔ ∃ h : x.arity = y.arity, h ▸ x.marked ≤ y.marked := by rfl

/-- At a common generating arity `n`, `QuotientLe ⟨n, G⟩ ⟨n, H⟩` is equivalent to `G ≤ H`. -/
@[grind =]
theorem quotientLe_mk_iff {n : ℕ} {G H : MarkedGroup n} :
    QuotientLe ⟨n, G⟩ ⟨n, H⟩ ↔ G ≤ H :=
  ⟨fun ⟨_, hle⟩ ↦ hle, fun hle ↦ ⟨rfl, hle⟩⟩

/-- Reflexivity of `SigmaMarkedGroup.QuotientLe`. -/
theorem quotientLe_refl (x : SigmaMarkedGroup) : QuotientLe x x := ⟨rfl, le_rfl⟩

/-- Transitivity of `SigmaMarkedGroup.QuotientLe`. -/
theorem quotientLe_trans {x y z : SigmaMarkedGroup} (hxy : QuotientLe x y)
    (hyz : QuotientLe y z) : QuotientLe x z := by
  rcases x with ⟨kx, Gx⟩
  rcases y with ⟨ky, Gy⟩
  rcases z with ⟨kz, Gz⟩
  rcases hxy with ⟨h1, hle1⟩
  dsimp only at h1 hle1
  subst h1
  rcases hyz with ⟨h2, hle2⟩
  dsimp only at h2 hle2
  subst h2
  exact ⟨rfl, le_trans hle1 hle2⟩

/-- Antisymmetry of `SigmaMarkedGroup.QuotientLe`. -/
theorem quotientLe_antisymm {x y : SigmaMarkedGroup} (hxy : QuotientLe x y)
    (hyx : QuotientLe y x) : x = y := by
  rcases x with ⟨kx, Gx⟩
  rcases y with ⟨ky, Gy⟩
  rcases hxy with ⟨h1, hle1⟩
  dsimp only at h1 hle1
  subst h1
  rcases hyx with ⟨_, hle2⟩
  dsimp only at hle2
  exact SigmaMarkedGroup.ext rfl (heq_of_eq (le_antisymm hle1 hle2))

/-- Partial order on `SigmaMarkedGroup` given by same-arity marked quotient dominance
`SigmaMarkedGroup.QuotientLe`. -/
instance instPartialOrder : PartialOrder SigmaMarkedGroup where
  le := QuotientLe
  le_refl := quotientLe_refl
  le_trans _ _ _ := quotientLe_trans
  le_antisymm _ _ := quotientLe_antisymm

/-- Definitional bridge `x ≤ y ↔ SigmaMarkedGroup.QuotientLe x y`. -/
theorem le_def {x y : SigmaMarkedGroup} : x ≤ y ↔ QuotientLe x y := by rfl

/-- At equal arity `n`, `⟨n, G⟩ ≤ ⟨n, H⟩` in `SigmaMarkedGroup` iff `G ≤ H`. -/
@[simp, grind =]
theorem mk_le_mk_iff {n : ℕ} {G H : MarkedGroup n} :
    (⟨n, G⟩ : SigmaMarkedGroup) ≤ ⟨n, H⟩ ↔ G ≤ H :=
  quotientLe_mk_iff

/-- Fiber order embedding `MarkedGroup n ↪o SigmaMarkedGroup` sending `G` to `⟨n, G⟩`. -/
def ofMarkedGroupOrderEmbedding (n : ℕ) : MarkedGroup n ↪o SigmaMarkedGroup where
  toFun G := ⟨n, G⟩
  inj' _ _ h := eq_of_heq (SigmaMarkedGroup.ext_iff.mp h).2
  map_rel_iff' := quotientLe_mk_iff

/-- Definitional unfolding of `SigmaMarkedGroup.ofMarkedGroupOrderEmbedding`. -/
theorem ofMarkedGroupOrderEmbedding_def (n : ℕ) :
    ofMarkedGroupOrderEmbedding n =
      ⟨⟨fun G ↦ ⟨n, G⟩, fun _ _ h ↦ eq_of_heq (SigmaMarkedGroup.ext_iff.mp h).2⟩,
        quotientLe_mk_iff⟩ := by rfl

/-- Evaluating `SigmaMarkedGroup.ofMarkedGroupOrderEmbedding n` at `G` yields `⟨n, G⟩`. -/
@[simp, grind =]
theorem ofMarkedGroupOrderEmbedding_apply (n : ℕ) (G : MarkedGroup n) :
    ofMarkedGroupOrderEmbedding n G = ⟨n, G⟩ := by rfl

/-- Distinct comparable elements in `SigmaMarkedGroup` whose carriers are both nontrivial. -/
theorem exists_quotientLe_nontrivial :
    ∃ x y : SigmaMarkedGroup,
      Nontrivial x.marked.Carrier ∧ Nontrivial y.marked.Carrier ∧ x ≠ y ∧ QuotientLe x y := by
  let G : MarkedGroup 2 := MarkedGroup.ofRelators {FreeGroup.of 0}
  refine ⟨⟨2, G⟩, ⟨2, ⊤⟩, MarkedGroup.nontrivial_carrier_ofRelators_singleton_zero 0,
    MarkedGroup.nontrivial_carrier_top_succ 1, fun h ↦ ?_, ⟨rfl, le_top⟩⟩
  exact MarkedGroup.ofRelators_singleton_of_ne_top 0
    (eq_of_heq (SigmaMarkedGroup.ext_iff.mp h).2)

/-- Incomparable elements in `SigmaMarkedGroup` whose carriers are both nontrivial. -/
theorem exists_not_quotientLe_nontrivial :
    ∃ x y : SigmaMarkedGroup,
      Nontrivial x.marked.Carrier ∧ Nontrivial y.marked.Carrier ∧ ¬ QuotientLe x y := by
  refine ⟨⟨1, ⊤⟩, ⟨2, ⊤⟩, MarkedGroup.nontrivial_carrier_top_succ 0,
    MarkedGroup.nontrivial_carrier_top_succ 1, ?_⟩
  rintro ⟨h, -⟩
  exact absurd h (by decide)

end Poset

section ResidualOperator

/-- Arity-indexed greatest residually-`C` operator on `SigmaMarkedGroup`, mapping `⟨n, G⟩` to
`⟨n, MarkedGroup.resMarkedGroup (C n) G⟩`. -/
@[expose]
def resSigmaMarkedGroup (C : ∀ n : ℕ, Set (MarkedGroup n)) (x : SigmaMarkedGroup) :
    SigmaMarkedGroup :=
  ⟨x.arity, MarkedGroup.resMarkedGroup (C x.arity) x.marked⟩

/-- Definitional unfolding of `SigmaMarkedGroup.resSigmaMarkedGroup`. -/
theorem resSigmaMarkedGroup_def (C : ∀ n : ℕ, Set (MarkedGroup n)) (x : SigmaMarkedGroup) :
    resSigmaMarkedGroup C x = ⟨x.arity, MarkedGroup.resMarkedGroup (C x.arity) x.marked⟩ := by rfl

/-- `SigmaMarkedGroup.resSigmaMarkedGroup C` preserves the generating arity of `x`. -/
@[simp, grind =]
theorem resSigmaMarkedGroup_arity (C : ∀ n : ℕ, Set (MarkedGroup n)) (x : SigmaMarkedGroup) :
    (resSigmaMarkedGroup C x).arity = x.arity := by rfl

/-- The marked component of `resSigmaMarkedGroup C x` is `resMarkedGroup (C x.arity) x.marked`. -/
@[simp, grind =]
theorem resSigmaMarkedGroup_marked (C : ∀ n : ℕ, Set (MarkedGroup n)) (x : SigmaMarkedGroup) :
    (resSigmaMarkedGroup C x).marked = MarkedGroup.resMarkedGroup (C x.arity) x.marked := by rfl

/-- `SigmaMarkedGroup.resSigmaMarkedGroup C` is deflationary (`resSigmaMarkedGroup C x ≤ x`). -/
theorem resSigmaMarkedGroup_le (C : ∀ n : ℕ, Set (MarkedGroup n)) (x : SigmaMarkedGroup) :
    resSigmaMarkedGroup C x ≤ x :=
  ⟨rfl, MarkedGroup.resMarkedGroup_le (C x.arity) x.marked⟩

/-- `SigmaMarkedGroup.resSigmaMarkedGroup C` is monotone on `SigmaMarkedGroup`. -/
theorem resSigmaMarkedGroup_mono (C : ∀ n : ℕ, Set (MarkedGroup n)) :
    Monotone (resSigmaMarkedGroup C) := by
  rintro ⟨kx, Gx⟩ ⟨ky, Gy⟩ ⟨h, hle⟩
  dsimp only at h hle
  subst h
  exact ⟨rfl, MarkedGroup.resMarkedGroup_mono (C kx) hle⟩

/-- `SigmaMarkedGroup.resSigmaMarkedGroup C` is idempotent. -/
@[simp, grind =]
theorem resSigmaMarkedGroup_idem (C : ∀ n : ℕ, Set (MarkedGroup n)) (x : SigmaMarkedGroup) :
    resSigmaMarkedGroup C (resSigmaMarkedGroup C x) = resSigmaMarkedGroup C x := by
  rcases x with ⟨n, G⟩
  exact SigmaMarkedGroup.ext rfl (heq_of_eq (MarkedGroup.resMarkedGroup_idem (C n) G))

end ResidualOperator

end SigmaMarkedGroup

end LimitGroup

/-!
### 2. Block Projections/Inclusions, `LimitGroup.MarkedGroup.directProd`, and
`LimitGroup.MarkedGroup.freeProd`
-/

namespace FreeGroup

section BlockMaps

/-- Left block projection `FreeGroup (Fin (k + m)) →* FreeGroup (Fin k)` sending the first `k`
generators identically and killing the last `m` generators. -/
def projLeft (k m : ℕ) : FreeGroup (Fin (k + m)) →* FreeGroup (Fin k) :=
  FreeGroup.lift (Sum.elim FreeGroup.of (fun _ ↦ 1) ∘ finSumFinEquiv.symm)

/-- Right block projection `FreeGroup (Fin (k + m)) →* FreeGroup (Fin m)` killing the first `k`
generators and sending the last `m` generators identically. -/
def projRight (k m : ℕ) : FreeGroup (Fin (k + m)) →* FreeGroup (Fin m) :=
  FreeGroup.lift (Sum.elim (fun _ ↦ 1) FreeGroup.of ∘ finSumFinEquiv.symm)

/-- Left block inclusion `FreeGroup (Fin k) →* FreeGroup (Fin (k + m))` on the first `k`
generators. -/
def blockInl (k m : ℕ) : FreeGroup (Fin k) →* FreeGroup (Fin (k + m)) :=
  FreeGroup.lift fun i ↦ FreeGroup.of (finSumFinEquiv (Sum.inl i))

/-- Right block inclusion `FreeGroup (Fin m) →* FreeGroup (Fin (k + m))` on the last `m`
generators. -/
def blockInr (k m : ℕ) : FreeGroup (Fin m) →* FreeGroup (Fin (k + m)) :=
  FreeGroup.lift fun j ↦ FreeGroup.of (finSumFinEquiv (Sum.inr j))

/-- Definitional unfolding of `FreeGroup.projLeft`. -/
theorem projLeft_def (k m : ℕ) :
    projLeft k m = FreeGroup.lift (Sum.elim FreeGroup.of (fun _ ↦ 1) ∘ finSumFinEquiv.symm) := by
  rfl

/-- Definitional unfolding of `FreeGroup.projRight`. -/
theorem projRight_def (k m : ℕ) :
    projRight k m = FreeGroup.lift (Sum.elim (fun _ ↦ 1) FreeGroup.of ∘ finSumFinEquiv.symm) := by
  rfl

/-- Definitional unfolding of `FreeGroup.blockInl`. -/
theorem blockInl_def (k m : ℕ) :
    blockInl k m = FreeGroup.lift fun i ↦ FreeGroup.of (finSumFinEquiv (Sum.inl i)) := by rfl

/-- Definitional unfolding of `FreeGroup.blockInr`. -/
theorem blockInr_def (k m : ℕ) :
    blockInr k m = FreeGroup.lift fun j ↦ FreeGroup.of (finSumFinEquiv (Sum.inr j)) := by rfl

/-- Left block projection `projLeft k m` preserves left-block generators `Fin.castAdd m i`. -/
@[simp, grind =]
theorem projLeft_of_castAdd (k m : ℕ) (i : Fin k) :
    projLeft k m (FreeGroup.of (Fin.castAdd m i)) = FreeGroup.of i := by
  have hi : finSumFinEquiv.symm (Fin.castAdd m i) = Sum.inl i :=
    finSumFinEquiv.symm_apply_apply (Sum.inl i)
  simp [projLeft, hi]

/-- Left block projection `projLeft k m` kills right-block generators `Fin.natAdd k j`. -/
@[simp, grind =]
theorem projLeft_of_natAdd (k m : ℕ) (j : Fin m) :
    projLeft k m (FreeGroup.of (Fin.natAdd k j)) = 1 := by
  have hj : finSumFinEquiv.symm (Fin.natAdd k j) = Sum.inr j :=
    finSumFinEquiv.symm_apply_apply (Sum.inr j)
  simp [projLeft, hj]

/-- Right block projection `projRight k m` kills left-block generators `Fin.castAdd m i`. -/
@[simp, grind =]
theorem projRight_of_castAdd (k m : ℕ) (i : Fin k) :
    projRight k m (FreeGroup.of (Fin.castAdd m i)) = 1 := by
  have hi : finSumFinEquiv.symm (Fin.castAdd m i) = Sum.inl i :=
    finSumFinEquiv.symm_apply_apply (Sum.inl i)
  simp [projRight, hi]

/-- Right block projection `projRight k m` preserves right-block generators `Fin.natAdd k j`. -/
@[simp, grind =]
theorem projRight_of_natAdd (k m : ℕ) (j : Fin m) :
    projRight k m (FreeGroup.of (Fin.natAdd k j)) = FreeGroup.of j := by
  have hj : finSumFinEquiv.symm (Fin.natAdd k j) = Sum.inr j :=
    finSumFinEquiv.symm_apply_apply (Sum.inr j)
  simp [projRight, hj]

/-- Left inclusion `blockInl k m` maps `FreeGroup.of i` to `FreeGroup.of (Fin.castAdd m i)`. -/
@[simp, grind =]
theorem blockInl_of (k m : ℕ) (i : Fin k) :
    blockInl k m (FreeGroup.of i) = FreeGroup.of (Fin.castAdd m i) := by
  simp [blockInl]

/-- Right inclusion `blockInr k m` maps `FreeGroup.of j` to `FreeGroup.of (Fin.natAdd k j)`. -/
@[simp, grind =]
theorem blockInr_of (k m : ℕ) (j : Fin m) :
    blockInr k m (FreeGroup.of j) = FreeGroup.of (Fin.natAdd k j) := by
  simp [blockInr]

/-- Left projection splits left block inclusion as a monoid homomorphism. -/
@[simp, grind =]
theorem projLeft_comp_blockInl (k m : ℕ) :
    (projLeft k m).comp (blockInl k m) = MonoidHom.id (FreeGroup (Fin k)) :=
  FreeGroup.ext_hom _ _ fun i ↦ by simp

/-- Right projection kills left block inclusion as a monoid homomorphism. -/
@[simp, grind =]
theorem projRight_comp_blockInl (k m : ℕ) :
    (projRight k m).comp (blockInl k m) = 1 :=
  FreeGroup.ext_hom _ _ fun i ↦ by simp

/-- Left projection kills right block inclusion as a monoid homomorphism. -/
@[simp, grind =]
theorem projLeft_comp_blockInr (k m : ℕ) :
    (projLeft k m).comp (blockInr k m) = 1 :=
  FreeGroup.ext_hom _ _ fun j ↦ by simp

/-- Right projection splits right block inclusion as a monoid homomorphism. -/
@[simp, grind =]
theorem projRight_comp_blockInr (k m : ℕ) :
    (projRight k m).comp (blockInr k m) = MonoidHom.id (FreeGroup (Fin m)) :=
  FreeGroup.ext_hom _ _ fun j ↦ by simp

/-- Elementwise splitting `projLeft k m (blockInl k m w) = w`. -/
@[simp, grind =]
theorem projLeft_blockInl (k m : ℕ) (w : FreeGroup (Fin k)) :
    projLeft k m (blockInl k m w) = w :=
  DFunLike.congr_fun (projLeft_comp_blockInl k m) w

/-- Elementwise vanishing `projRight k m (blockInl k m w) = 1`. -/
@[simp, grind =]
theorem projRight_blockInl (k m : ℕ) (w : FreeGroup (Fin k)) :
    projRight k m (blockInl k m w) = 1 :=
  DFunLike.congr_fun (projRight_comp_blockInl k m) w

/-- Elementwise vanishing `projLeft k m (blockInr k m w) = 1`. -/
@[simp, grind =]
theorem projLeft_blockInr (k m : ℕ) (w : FreeGroup (Fin m)) :
    projLeft k m (blockInr k m w) = 1 :=
  DFunLike.congr_fun (projLeft_comp_blockInr k m) w

/-- Elementwise splitting `projRight k m (blockInr k m w) = w`. -/
@[simp, grind =]
theorem projRight_blockInr (k m : ℕ) (w : FreeGroup (Fin m)) :
    projRight k m (blockInr k m w) = w :=
  DFunLike.congr_fun (projRight_comp_blockInr k m) w

end BlockMaps

end FreeGroup

namespace LimitGroup.MarkedGroup

open TauCeti.LimitGroup
open TauCeti.LimitGroup.MarkedGroup

section DirectAndFreeProd

variable {k m : ℕ}

/-- Marked direct product `directProd G H : MarkedGroup (k + m)` of `G : MarkedGroup k` and
`H : MarkedGroup m`, with kernel `π₁⁻¹(G.ker) ⊓ π₂⁻¹(H.ker)`. -/
def directProd (G : MarkedGroup k) (H : MarkedGroup m) : MarkedGroup (k + m) :=
  @TauCeti.LimitGroup.MarkedGroup.mk (k + m)
    (G.ker.comap (FreeGroup.projLeft k m) ⊓ H.ker.comap (FreeGroup.projRight k m))
    (Subgroup.normal_inf_normal _ _)

/-- Kernel formula for `LimitGroup.MarkedGroup.directProd`. -/
theorem ker_directProd (G : MarkedGroup k) (H : MarkedGroup m) :
    (directProd G H).ker =
      G.ker.comap (FreeGroup.projLeft k m) ⊓ H.ker.comap (FreeGroup.projRight k m) := by rfl

/-- `w ∈ (directProd G H).ker` holds iff its block projections lie in `G.ker` and `H.ker`. -/
@[simp, grind =]
theorem mem_ker_directProd_iff {G : MarkedGroup k} {H : MarkedGroup m}
    {w : FreeGroup (Fin (k + m))} :
    w ∈ (directProd G H).ker ↔
      FreeGroup.projLeft k m w ∈ G.ker ∧ FreeGroup.projRight k m w ∈ H.ker := by rfl

/-- Pulling `directProd G H` back along `FreeGroup.blockInl k m` recovers `G`. -/
@[simp]
theorem comap_blockInl_directProd (G : MarkedGroup k) (H : MarkedGroup m) :
    (directProd G H).comap (FreeGroup.blockInl k m) = G := by
  ext w
  simp [H.ker.one_mem]

/-- Pulling `directProd G H` back along `FreeGroup.blockInr k m` recovers `H`. -/
@[simp]
theorem comap_blockInr_directProd (G : MarkedGroup k) (H : MarkedGroup m) :
    (directProd G H).comap (FreeGroup.blockInr k m) = H := by
  ext w
  simp [G.ker.one_mem]

private def directProdToProdHom (G : MarkedGroup k) (H : MarkedGroup m) :
    (directProd G H).Carrier →* G.Carrier × H.Carrier :=
  QuotientGroup.lift (directProd G H).ker
    (((QuotientGroup.mk' G.ker).comp (FreeGroup.projLeft k m)).prod
      ((QuotientGroup.mk' H.ker).comp (FreeGroup.projRight k m)))
    fun w hw ↦ Prod.ext
      ((QuotientGroup.eq_one_iff (FreeGroup.projLeft k m w)).mpr hw.1)
      ((QuotientGroup.eq_one_iff (FreeGroup.projRight k m w)).mpr hw.2)

private lemma directProdToProdHom_mk (G : MarkedGroup k) (H : MarkedGroup m)
    (w : FreeGroup (Fin (k + m))) :
    directProdToProdHom G H (QuotientGroup.mk w) =
      (QuotientGroup.mk (FreeGroup.projLeft k m w),
        QuotientGroup.mk (FreeGroup.projRight k m w)) := rfl

/-- Canonical group isomorphism `(directProd G H).Carrier ≃* G.Carrier × H.Carrier`. -/
def directProdCarrierEquiv (G : MarkedGroup k) (H : MarkedGroup m) :
    (directProd G H).Carrier ≃* G.Carrier × H.Carrier where
  toFun := directProdToProdHom G H
  invFun p :=
    Quotient.liftOn₂ p.1 p.2
      (fun u v ↦ (QuotientGroup.mk (FreeGroup.blockInl k m u * FreeGroup.blockInr k m v) :
        (directProd G H).Carrier))
      fun u₁ v₁ u₂ v₂ hu hv ↦ by
        have hu' : u₁⁻¹ * u₂ ∈ G.ker := QuotientGroup.leftRel_apply.mp hu
        have hv' : v₁⁻¹ * v₂ ∈ H.ker := QuotientGroup.leftRel_apply.mp hv
        exact QuotientGroup.eq.mpr ⟨by simpa [mul_assoc] using hu',
          by simpa [mul_assoc] using hv'⟩
  left_inv x := QuotientGroup.induction_on x fun _ ↦ QuotientGroup.eq.mpr ⟨by simp, by simp⟩
  right_inv := by
    rintro ⟨x, y⟩
    refine QuotientGroup.induction_on x fun u ↦ QuotientGroup.induction_on y fun v ↦ ?_
    dsimp only
    rw [Quotient.liftOn₂_mk, directProdToProdHom_mk]
    ext <;> simp
  map_mul' := map_mul (directProdToProdHom G H)

/-- On a coset `QuotientGroup.mk w`, `directProdCarrierEquiv` applies `projLeft` and `projRight`. -/
@[simp, grind =]
theorem directProdCarrierEquiv_apply_mk (G : MarkedGroup k) (H : MarkedGroup m)
    (w : FreeGroup (Fin (k + m))) :
    directProdCarrierEquiv G H (QuotientGroup.mk w) =
      (QuotientGroup.mk (FreeGroup.projLeft k m w),
        QuotientGroup.mk (FreeGroup.projRight k m w)) := by rfl

/-- `(directProdCarrierEquiv).symm` sends `(mk u, mk v)` to `mk (blockInl u * blockInr v)`. -/
@[simp, grind =]
theorem directProdCarrierEquiv_symm_apply_mk (G : MarkedGroup k) (H : MarkedGroup m)
    (u : FreeGroup (Fin k)) (v : FreeGroup (Fin m)) :
    (directProdCarrierEquiv G H).symm (QuotientGroup.mk u, QuotientGroup.mk v) =
      QuotientGroup.mk (FreeGroup.blockInl k m u * FreeGroup.blockInr k m v) := by rfl

/-- `directProdCarrierEquiv` maps left-block generators `Fin.castAdd m i` to `(G.gen i, 1)`. -/
@[simp, grind =]
theorem directProdCarrierEquiv_gen_castAdd (G : MarkedGroup k) (H : MarkedGroup m) (i : Fin k) :
    directProdCarrierEquiv G H ((directProd G H).gen (Fin.castAdd m i)) = (G.gen i, 1) := by
  rw [gen_def, gen_def, directProdCarrierEquiv_apply_mk, FreeGroup.projLeft_of_castAdd,
    FreeGroup.projRight_of_castAdd, QuotientGroup.mk_one]

/-- `directProdCarrierEquiv` maps right-block generators `Fin.natAdd k j` to `(1, H.gen j)`. -/
@[simp, grind =]
theorem directProdCarrierEquiv_gen_natAdd (G : MarkedGroup k) (H : MarkedGroup m) (j : Fin m) :
    directProdCarrierEquiv G H ((directProd G H).gen (Fin.natAdd k j)) = (1, H.gen j) := by
  rw [gen_def, gen_def, directProdCarrierEquiv_apply_mk, FreeGroup.projLeft_of_natAdd,
    FreeGroup.projRight_of_natAdd, QuotientGroup.mk_one]

/-- The `4`-marked direct product `directProd (⊤ : MarkedGroup 2) (⊤ : MarkedGroup 2)` does not
belong to `commTransitiveMarkings 4` (`𝔽₂ × 𝔽₂` is not commutative transitive). -/
theorem top_directProd_top_notMem_commTransitiveMarkings :
    directProd (⊤ : MarkedGroup 2) (⊤ : MarkedGroup 2) ∉ commTransitiveMarkings 4 := by
  rw [mem_commTransitiveMarkings_iff]
  let e₀ : (⊤ : MarkedGroup 2).Carrier ≃* FreeGroup (Fin 2) :=
    (QuotientGroup.quotientMulEquivOfEq (ker_top (n := 2))).trans QuotientGroup.quotientBot
  let e := (directProdCarrierEquiv (⊤ : MarkedGroup 2) (⊤ : MarkedGroup 2)).trans
    (e₀.prodCongr e₀)
  exact fun hct ↦ Group.not_isCommTransitive_prod_freeGroup (e.isCommTransitive_iff.mp hct)

/-- Marked free product `freeProd G H : MarkedGroup (k + m)` of `G : MarkedGroup k` and
`H : MarkedGroup m`, presented by `ι₁(G.ker) ∪ ι₂(H.ker)`. -/
def freeProd (G : MarkedGroup k) (H : MarkedGroup m) : MarkedGroup (k + m) :=
  ofRelators (FreeGroup.blockInl k m '' (G.ker : Set (FreeGroup (Fin k))) ∪
    FreeGroup.blockInr k m '' (H.ker : Set (FreeGroup (Fin m))))

/-- Definitional unfolding of `LimitGroup.MarkedGroup.freeProd`. -/
theorem freeProd_def (G : MarkedGroup k) (H : MarkedGroup m) :
    freeProd G H =
      ofRelators (FreeGroup.blockInl k m '' (G.ker : Set (FreeGroup (Fin k))) ∪
        FreeGroup.blockInr k m '' (H.ker : Set (FreeGroup (Fin m)))) := by rfl

/-- Kernel formula for `LimitGroup.MarkedGroup.freeProd`. -/
@[simp]
theorem ker_freeProd (G : MarkedGroup k) (H : MarkedGroup m) :
    (freeProd G H).ker =
      Subgroup.normalClosure (FreeGroup.blockInl k m '' (G.ker : Set (FreeGroup (Fin k))) ∪
        FreeGroup.blockInr k m '' (H.ker : Set (FreeGroup (Fin m)))) := by
  rw [freeProd_def, ker_ofRelators]

private def freeProdWordToCoprodHom (G : MarkedGroup k) (H : MarkedGroup m) :
    FreeGroup (Fin (k + m)) →* Monoid.Coprod G.Carrier H.Carrier :=
  FreeGroup.lift
    (Sum.elim (fun i ↦ Monoid.Coprod.inl (G.gen i)) (fun j ↦ Monoid.Coprod.inr (H.gen j)) ∘
      finSumFinEquiv.symm)

private lemma freeProdWordToCoprodHom_comp_blockInl (G : MarkedGroup k) (H : MarkedGroup m) :
    (freeProdWordToCoprodHom G H).comp (FreeGroup.blockInl k m) =
      Monoid.Coprod.inl.comp (QuotientGroup.mk' G.ker) :=
  FreeGroup.ext_hom _ _ fun i ↦ by
    have hi : finSumFinEquiv.symm (Fin.castAdd m i) = Sum.inl i :=
      finSumFinEquiv.symm_apply_apply (Sum.inl i)
    simp [freeProdWordToCoprodHom, hi, gen_def]

private lemma freeProdWordToCoprodHom_comp_blockInr (G : MarkedGroup k) (H : MarkedGroup m) :
    (freeProdWordToCoprodHom G H).comp (FreeGroup.blockInr k m) =
      Monoid.Coprod.inr.comp (QuotientGroup.mk' H.ker) :=
  FreeGroup.ext_hom _ _ fun j ↦ by
    have hj : finSumFinEquiv.symm (Fin.natAdd k j) = Sum.inr j :=
      finSumFinEquiv.symm_apply_apply (Sum.inr j)
    simp [freeProdWordToCoprodHom, hj, gen_def]

private def freeProdToCoprodHom (G : MarkedGroup k) (H : MarkedGroup m) :
    (freeProd G H).Carrier →* Monoid.Coprod G.Carrier H.Carrier :=
  QuotientGroup.lift (freeProd G H).ker (freeProdWordToCoprodHom G H) <| by
    rw [ker_freeProd]
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
    · change (freeProdWordToCoprodHom G H).comp (FreeGroup.blockInl k m) u = 1
      rw [freeProdWordToCoprodHom_comp_blockInl, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        (QuotientGroup.eq_one_iff u).mpr hu, map_one]
    · change (freeProdWordToCoprodHom G H).comp (FreeGroup.blockInr k m) v = 1
      rw [freeProdWordToCoprodHom_comp_blockInr, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        (QuotientGroup.eq_one_iff v).mpr hv, map_one]

private def coprodToFreeProdHom (G : MarkedGroup k) (H : MarkedGroup m) :
    Monoid.Coprod G.Carrier H.Carrier →* (freeProd G H).Carrier :=
  Monoid.Coprod.lift
    (QuotientGroup.lift G.ker ((QuotientGroup.mk' (freeProd G H).ker).comp (FreeGroup.blockInl k m))
      fun u hu ↦ by
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff, ker_freeProd]
        exact Subgroup.subset_normalClosure (Or.inl ⟨u, hu, rfl⟩))
    (QuotientGroup.lift H.ker ((QuotientGroup.mk' (freeProd G H).ker).comp (FreeGroup.blockInr k m))
      fun v hv ↦ by
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff, ker_freeProd]
        exact Subgroup.subset_normalClosure (Or.inr ⟨v, hv, rfl⟩))

/-- Canonical group isomorphism `(freeProd G H).Carrier ≃* Monoid.Coprod G.Carrier H.Carrier` onto
the group coproduct (free product) of carriers. -/
noncomputable def freeProdCarrierEquiv (G : MarkedGroup k) (H : MarkedGroup m) :
    (freeProd G H).Carrier ≃* Monoid.Coprod G.Carrier H.Carrier :=
  MonoidHom.toMulEquiv (freeProdToCoprodHom G H) (coprodToFreeProdHom G H)
    (by
      have hcomp :
          ((coprodToFreeProdHom G H).comp (freeProdToCoprodHom G H)).comp
              (QuotientGroup.mk' (freeProd G H).ker) =
            QuotientGroup.mk' (freeProd G H).ker :=
        FreeGroup.ext_hom _ _ fun s ↦ by
          obtain ⟨ab, hab⟩ := finSumFinEquiv.surjective s
          subst hab
          rcases ab with i | j
          · simp [freeProdToCoprodHom, freeProdWordToCoprodHom, coprodToFreeProdHom, gen_def]
          · simp [freeProdToCoprodHom, freeProdWordToCoprodHom, coprodToFreeProdHom, gen_def]
      refine MonoidHom.ext fun x ↦ QuotientGroup.induction_on x fun w ↦ ?_
      exact DFunLike.congr_fun hcomp w)
    (Monoid.Coprod.hom_ext
      (MonoidHom.ext fun x ↦ QuotientGroup.induction_on x fun u ↦ by
        change freeProdWordToCoprodHom G H (FreeGroup.blockInl k m u) =
          Monoid.Coprod.inl (QuotientGroup.mk u)
        exact DFunLike.congr_fun (freeProdWordToCoprodHom_comp_blockInl G H) u)
      (MonoidHom.ext fun y ↦ QuotientGroup.induction_on y fun v ↦ by
        change freeProdWordToCoprodHom G H (FreeGroup.blockInr k m v) =
          Monoid.Coprod.inr (QuotientGroup.mk v)
        exact DFunLike.congr_fun (freeProdWordToCoprodHom_comp_blockInr G H) v))

/-- On a coset `QuotientGroup.mk w`, `freeProdCarrierEquiv` lifts the block coproduct inclusions. -/
@[simp, grind =]
theorem freeProdCarrierEquiv_apply_mk (G : MarkedGroup k) (H : MarkedGroup m)
    (w : FreeGroup (Fin (k + m))) :
    freeProdCarrierEquiv G H (QuotientGroup.mk (s := (freeProd G H).ker) w) =
      FreeGroup.lift
        (Sum.elim (fun i ↦ Monoid.Coprod.inl (G.gen i)) (fun j ↦ Monoid.Coprod.inr (H.gen j)) ∘
          finSumFinEquiv.symm) w := by rfl

/-- The inverse of `freeProdCarrierEquiv` sends `Coprod.inl (mk u)` to `mk (blockInl k m u)`. -/
@[simp, grind =]
theorem freeProdCarrierEquiv_symm_inl_mk (G : MarkedGroup k) (H : MarkedGroup m)
    (u : FreeGroup (Fin k)) :
    (freeProdCarrierEquiv G H).symm (Monoid.Coprod.inl (QuotientGroup.mk u)) =
      QuotientGroup.mk (FreeGroup.blockInl k m u) :=
  (MulEquiv.symm_apply_eq (freeProdCarrierEquiv G H)).mpr
    (DFunLike.congr_fun (freeProdWordToCoprodHom_comp_blockInl G H) u).symm

/-- The inverse of `freeProdCarrierEquiv` sends `Coprod.inr (mk v)` to `mk (blockInr k m v)`. -/
@[simp, grind =]
theorem freeProdCarrierEquiv_symm_inr_mk (G : MarkedGroup k) (H : MarkedGroup m)
    (v : FreeGroup (Fin m)) :
    (freeProdCarrierEquiv G H).symm (Monoid.Coprod.inr (QuotientGroup.mk v)) =
      QuotientGroup.mk (FreeGroup.blockInr k m v) :=
  (MulEquiv.symm_apply_eq (freeProdCarrierEquiv G H)).mpr
    (DFunLike.congr_fun (freeProdWordToCoprodHom_comp_blockInr G H) v).symm

/-- `freeProdCarrierEquiv` maps left generators `Fin.castAdd m i` to `Coprod.inl (G.gen i)`. -/
@[simp, grind =]
theorem freeProdCarrierEquiv_gen_castAdd (G : MarkedGroup k) (H : MarkedGroup m) (i : Fin k) :
    freeProdCarrierEquiv G H ((freeProd G H).gen (Fin.castAdd m i)) =
      Monoid.Coprod.inl (G.gen i) := by
  have hi : finSumFinEquiv.symm (Fin.castAdd m i) = Sum.inl i :=
    finSumFinEquiv.symm_apply_apply (Sum.inl i)
  rw [gen_def, freeProdCarrierEquiv_apply_mk]
  simp [hi]

/-- `freeProdCarrierEquiv` maps right generators `Fin.natAdd k j` to `Coprod.inr (H.gen j)`. -/
@[simp, grind =]
theorem freeProdCarrierEquiv_gen_natAdd (G : MarkedGroup k) (H : MarkedGroup m) (j : Fin m) :
    freeProdCarrierEquiv G H ((freeProd G H).gen (Fin.natAdd k j)) =
      Monoid.Coprod.inr (H.gen j) := by
  have hj : finSumFinEquiv.symm (Fin.natAdd k j) = Sum.inr j :=
    finSumFinEquiv.symm_apply_apply (Sum.inr j)
  rw [gen_def, freeProdCarrierEquiv_apply_mk]
  simp [hj]

/-- Pulling `freeProd G H` back along `FreeGroup.blockInl k m` recovers `G`. -/
@[simp]
theorem comap_blockInl_freeProd (G : MarkedGroup k) (H : MarkedGroup m) :
    (freeProd G H).comap (FreeGroup.blockInl k m) = G := by
  ext u
  rw [mem_comap_ker]
  refine ⟨fun hu ↦ ?_, fun hu ↦ by
    rw [ker_freeProd]
    exact Subgroup.subset_normalClosure (Or.inl ⟨u, hu, rfl⟩)⟩
  have hmk : (QuotientGroup.mk (FreeGroup.blockInl k m u) : (freeProd G H).Carrier) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hu
  have hcop := congrArg (Monoid.Coprod.fst ∘ freeProdCarrierEquiv G H) hmk
  have heval : freeProdCarrierEquiv G H (QuotientGroup.mk (FreeGroup.blockInl k m u)) =
      Monoid.Coprod.inl (QuotientGroup.mk u) :=
    DFunLike.congr_fun (freeProdWordToCoprodHom_comp_blockInl G H) u
  simp only [Function.comp_apply, heval, Monoid.Coprod.fst_apply_inl, map_one] at hcop
  exact (QuotientGroup.eq_one_iff u).mp hcop

/-- Pulling `freeProd G H` back along `FreeGroup.blockInr k m` recovers `H`. -/
@[simp]
theorem comap_blockInr_freeProd (G : MarkedGroup k) (H : MarkedGroup m) :
    (freeProd G H).comap (FreeGroup.blockInr k m) = H := by
  ext v
  rw [mem_comap_ker]
  refine ⟨fun hv ↦ ?_, fun hv ↦ by
    rw [ker_freeProd]
    exact Subgroup.subset_normalClosure (Or.inr ⟨v, hv, rfl⟩)⟩
  have hmk : (QuotientGroup.mk (FreeGroup.blockInr k m v) : (freeProd G H).Carrier) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hv
  have hcop := congrArg (Monoid.Coprod.snd ∘ freeProdCarrierEquiv G H) hmk
  have heval : freeProdCarrierEquiv G H (QuotientGroup.mk (FreeGroup.blockInr k m v)) =
      Monoid.Coprod.inr (QuotientGroup.mk v) :=
    DFunLike.congr_fun (freeProdWordToCoprodHom_comp_blockInr G H) v
  simp only [Function.comp_apply, heval, Monoid.Coprod.snd_apply_inr, map_one] at hcop
  exact (QuotientGroup.eq_one_iff v).mp hcop

end DirectAndFreeProd

/-! ### 3. Shifted-Transposition Non-Finitely-Presented `2`-Marked Group -/

section ShiftLimitMarkedGroup

/-- Permutation representation `FreeGroup (Fin 2) →* Equiv.Perm ℤ` sending `0` to
`Equiv.swap 0 ((j : ℤ) + 1)` and `1` to `Equiv.addRight (1 : ℤ)`. -/
def shiftPermHom (j : ℕ) : FreeGroup (Fin 2) →* Equiv.Perm ℤ :=
  FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then Equiv.swap 0 ((j : ℤ) + 1) else Equiv.addRight 1

/-- Definitional unfolding of `LimitGroup.MarkedGroup.shiftPermHom`. -/
theorem shiftPermHom_def (j : ℕ) :
    shiftPermHom j =
      FreeGroup.lift fun i : Fin 2 ↦
        if i = 0 then Equiv.swap 0 ((j : ℤ) + 1) else Equiv.addRight 1 := by rfl

/-- `shiftPermHom j` sends `FreeGroup.of 0` to `Equiv.swap 0 ((j : ℤ) + 1)`. -/
@[simp, grind =]
theorem shiftPermHom_of_zero (j : ℕ) :
    shiftPermHom j (FreeGroup.of 0) = Equiv.swap 0 ((j : ℤ) + 1) := by simp [shiftPermHom_def]

/-- `shiftPermHom j` sends `FreeGroup.of 1` to `Equiv.addRight 1`. -/
@[simp, grind =]
theorem shiftPermHom_of_one (j : ℕ) :
    shiftPermHom j (FreeGroup.of 1) = Equiv.addRight 1 := by simp [shiftPermHom_def]

private lemma addRight_one_pow_apply (n : ℕ) (x : ℤ) :
    (Equiv.addRight (1 : ℤ) ^ n) x = x + n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change (x + ↑n) + 1 = x + ↑(n + 1)
    omega

private lemma addRight_one_inv_pow_apply (n : ℕ) (x : ℤ) :
    ((Equiv.addRight (1 : ℤ))⁻¹ ^ n) x = x - n := by
  have hinv (z : ℤ) : (Equiv.addRight (1 : ℤ))⁻¹ z = z - 1 := by
    apply (Equiv.addRight (1 : ℤ)).injective
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    change z = (z - 1) + 1
    omega
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, hinv]
    omega

private def shiftCommWord (m : ℕ) : FreeGroup (Fin 2) :=
  let a := FreeGroup.of (0 : Fin 2)
  let b := FreeGroup.of (1 : Fin 2) ^ (m + 1) * a * (FreeGroup.of (1 : Fin 2))⁻¹ ^ (m + 1)
  a * b * a⁻¹ * b⁻¹

private lemma shiftPermHom_shiftCommWord_of_lt {m j : ℕ} (h : m < j) :
    shiftPermHom j (shiftCommWord m) = 1 := by
  dsimp only [shiftCommWord]
  simp only [map_mul, map_inv, map_pow, shiftPermHom_of_zero, shiftPermHom_of_one]
  rw [mul_inv_eq_iff_eq_mul, one_mul, mul_inv_eq_iff_eq_mul]
  ext x
  simp only [Equiv.Perm.mul_apply, addRight_one_pow_apply, addRight_one_inv_pow_apply,
    Equiv.swap_apply_def]
  split_ifs <;> omega

private lemma shiftPermHom_shiftCommWord_self (m : ℕ) :
    shiftPermHom m (shiftCommWord m) ≠ 1 := by
  dsimp only [shiftCommWord]
  simp only [map_mul, map_inv, map_pow, shiftPermHom_of_zero, shiftPermHom_of_one]
  rw [ne_eq, mul_inv_eq_iff_eq_mul, one_mul, mul_inv_eq_iff_eq_mul]
  intro h
  have h0 := Equiv.Perm.ext_iff.mp h ((m : ℤ) + 1)
  simp only [Equiv.Perm.mul_apply, addRight_one_pow_apply, addRight_one_inv_pow_apply,
    Equiv.swap_apply_def] at h0
  split_ifs at h0 <;> omega

/-- Tail kernel intersection `⋂_{j ≥ m} (shiftPermHom j).ker` in `FreeGroup (Fin 2)`. -/
def shiftTailSubgroup (m : ℕ) : Subgroup (FreeGroup (Fin 2)) :=
  ⨅ j ≥ m, (shiftPermHom j).ker

/-- Definitional unfolding of `LimitGroup.MarkedGroup.shiftTailSubgroup`. -/
theorem shiftTailSubgroup_def (m : ℕ) :
    shiftTailSubgroup m = ⨅ j ≥ m, (shiftPermHom j).ker := by rfl

/-- A word `w` lies in `shiftTailSubgroup m` iff `shiftPermHom j w = 1` for all `j ≥ m`. -/
@[simp, grind =]
theorem mem_shiftTailSubgroup_iff {m : ℕ} {w : FreeGroup (Fin 2)} :
    w ∈ shiftTailSubgroup m ↔ ∀ j ≥ m, shiftPermHom j w = 1 := by
  simp [shiftTailSubgroup_def]

/-- `LimitGroup.MarkedGroup.shiftTailSubgroup m` is normal in `FreeGroup (Fin 2)`. -/
instance instNormalShiftTailSubgroup (m : ℕ) : (shiftTailSubgroup m).Normal :=
  ⟨fun n hn g ↦ mem_shiftTailSubgroup_iff.mpr fun j hj ↦
    (shiftPermHom j).normal_ker.conj_mem n (mem_shiftTailSubgroup_iff.mp hn j hj) g⟩

/-- `LimitGroup.MarkedGroup.shiftTailSubgroup` is monotone in `m`. -/
theorem shiftTailSubgroup_mono : Monotone shiftTailSubgroup :=
  fun _ _ hm _ hw ↦ mem_shiftTailSubgroup_iff.mpr fun j hj ↦
    mem_shiftTailSubgroup_iff.mp hw j (le_trans hm hj)

private lemma mem_iSup_shiftTailSubgroup {w : FreeGroup (Fin 2)} :
    w ∈ (⨆ m : ℕ, shiftTailSubgroup m) ↔ ∃ m : ℕ, w ∈ shiftTailSubgroup m :=
  Subgroup.mem_iSup_of_directed shiftTailSubgroup_mono.directed_le

/-- Normality of the ascending union `⨆ m : ℕ, shiftTailSubgroup m`. -/
instance instNormalISupShiftTailSubgroup : (⨆ m : ℕ, shiftTailSubgroup m).Normal :=
  ⟨fun n hn g ↦ by
    rw [mem_iSup_shiftTailSubgroup] at hn ⊢
    obtain ⟨m, hm⟩ := hn
    exact ⟨m, (instNormalShiftTailSubgroup m).conj_mem n hm g⟩⟩

/-- The `2`-marked group whose kernel is the ascending union `⨆ m : ℕ, shiftTailSubgroup m` of
tail permutation kernels in `Equiv.Perm ℤ`. -/
def shiftLimitMarkedGroup : MarkedGroup 2 :=
  ⟨⨆ m : ℕ, shiftTailSubgroup m⟩

/-- Definitional unfolding of `LimitGroup.MarkedGroup.shiftLimitMarkedGroup`. -/
theorem shiftLimitMarkedGroup_def :
    shiftLimitMarkedGroup = ⟨⨆ m : ℕ, shiftTailSubgroup m⟩ := by rfl

/-- The relator kernel of `shiftLimitMarkedGroup` is `⨆ m : ℕ, shiftTailSubgroup m`. -/
@[simp, grind =]
theorem ker_shiftLimitMarkedGroup :
    shiftLimitMarkedGroup.ker = ⨆ m : ℕ, shiftTailSubgroup m := by rfl

/-- The second marked generator `shiftLimitMarkedGroup.gen 1` is non-identity in
`shiftLimitMarkedGroup.Carrier`. -/
theorem shiftLimitMarkedGroup_gen_one_ne_one : shiftLimitMarkedGroup.gen 1 ≠ 1 := by
  intro h
  have hmem := (shiftLimitMarkedGroup.gen_eq_one_iff 1).mp h
  rw [ker_shiftLimitMarkedGroup, mem_iSup_shiftTailSubgroup] at hmem
  obtain ⟨m, hm⟩ := hmem
  have hm' := mem_shiftTailSubgroup_iff.mp hm m le_rfl
  rw [shiftPermHom_of_one] at hm'
  have h0 := Equiv.Perm.ext_iff.mp hm' 0
  simp at h0

/-- The carrier group `shiftLimitMarkedGroup.Carrier` is nontrivial. -/
theorem nontrivial_carrier_shiftLimitMarkedGroup : Nontrivial shiftLimitMarkedGroup.Carrier :=
  ⟨⟨shiftLimitMarkedGroup.gen 1, 1, shiftLimitMarkedGroup_gen_one_ne_one⟩⟩

/-- The `2`-marked group `LimitGroup.MarkedGroup.shiftLimitMarkedGroup` is not finitely
presented. -/
theorem not_isFinitelyPresented_shiftLimitMarkedGroup :
    ¬ shiftLimitMarkedGroup.IsFinitelyPresented := by
  rw [isFinitelyPresented_iff]
  rintro ⟨R, hR⟩
  have hR_sub : ∀ w ∈ R, ∃ m : ℕ, w ∈ shiftTailSubgroup m := fun w hw ↦ by
    rw [← mem_iSup_shiftTailSubgroup, ← ker_shiftLimitMarkedGroup, hR]
    exact Subgroup.subset_normalClosure hw
  choose f hf using hR_sub
  let M : ℕ := R.attach.sup fun x ↦ f x.1 x.2
  have hR_le : (R : Set (FreeGroup (Fin 2))) ⊆ shiftTailSubgroup M := fun w hw ↦
    shiftTailSubgroup_mono
      (Finset.le_sup (f := fun x : {x // x ∈ R} ↦ f x.1 x.2) (Finset.mem_attach R ⟨w, hw⟩))
      (hf w hw)
  have hclosure_le : Subgroup.normalClosure (R : Set (FreeGroup (Fin 2))) ≤ shiftTailSubgroup M :=
    Subgroup.normalClosure_le_normal hR_le
  have hw_mem : shiftCommWord M ∈ shiftLimitMarkedGroup.ker := by
    rw [ker_shiftLimitMarkedGroup, mem_iSup_shiftTailSubgroup]
    exact ⟨M + 1, mem_shiftTailSubgroup_iff.mpr fun _ _ ↦
      shiftPermHom_shiftCommWord_of_lt (by omega)⟩
  rw [hR] at hw_mem
  exact shiftPermHom_shiftCommWord_self M
    (mem_shiftTailSubgroup_iff.mp (hclosure_le hw_mem) M le_rfl)

/-- Non-vacuity positive witness: there exists a `2`-marked group distinct from `⊤` with a
nontrivial carrier that is finitely presented. -/
theorem exists_isFinitelyPresented_nontrivial :
    ∃ G : MarkedGroup 2, Nontrivial G.Carrier ∧ G ≠ ⊤ ∧ G.IsFinitelyPresented :=
  ⟨ofRelators {FreeGroup.of 0}, nontrivial_carrier_ofRelators_singleton_zero 0,
    ofRelators_singleton_of_ne_top 0, ⟨{FreeGroup.of 0}, by simp⟩⟩

/-- Non-tautology negative witness: `shiftLimitMarkedGroup` is a `2`-marked group with a nontrivial
carrier that is not finitely presented. -/
theorem exists_not_isFinitelyPresented_nontrivial :
    ∃ G : MarkedGroup 2, Nontrivial G.Carrier ∧ ¬ G.IsFinitelyPresented :=
  ⟨shiftLimitMarkedGroup, nontrivial_carrier_shiftLimitMarkedGroup,
    not_isFinitelyPresented_shiftLimitMarkedGroup⟩

end ShiftLimitMarkedGroup

end LimitGroup.MarkedGroup
