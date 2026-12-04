module

public import PaperLib.AlgebraicTopology.EquivariantOperad.TransferOrder

import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.GroupTheory.Coset.Basic

/-!
# Full Faithfulness of the Homotopy Transfer-Order Functor

This module proves unconditionally under standard Lean axioms that for every group `G : Type u`
(without any finiteness assumption on `G`), the homotopy-category functor
`hoNInftyToTransferOrder G : HoNInftyOperad G ⥤ SubgroupTransferOrder G` is **full** and
**faithful** (Blumberg–Hill 2015, Theorem 4.19).

## Main declarations

- `CategoryTheory.NInftyOperad.isWeakEquivalence_hadamardFst_of_le`: whenever
  `O₁.toSubgroupTransferOrder ≤ O₂.toSubgroupTransferOrder`, the first Hadamard projection
  `hadamardFst O₁ O₂ : O₁.hadamard O₂ ⟶ O₁` is a weak equivalence of $N_\infty$-operads.
- `CategoryTheory.NInftyOperad.hoFunctor_map_eq`: any two parallel morphisms
  `f₁, f₂ : O₁ ⟶ O₂` in `NInftyOperad G` have equal images `(hoFunctor G).map f₁ = (hoFunctor
  G).map f₂` in `HoNInftyOperad G`.
- `CategoryTheory.hoNInftyCanonicalHom`: canonical morphism
  `(hoFunctor G).obj O₁ ⟶ (hoFunctor G).obj O₂` whenever
  `O₁.toSubgroupTransferOrder ≤ O₂.toSubgroupTransferOrder`.
- `CategoryTheory.faithful_hoNInftyToTransferOrder`,
  `CategoryTheory.full_hoNInftyToTransferOrder`: `Faithful` and `Full` theorems for
  `hoNInftyToTransferOrder G : HoNInftyOperad G ⥤ SubgroupTransferOrder G`.

## Source correspondence

- A. J. Blumberg and M. A. Hill, *Operadic multiplications in equivariant spectra, norms, and
  transfers*, Adv. Math. 285 (2015), Theorem 4.19 (`hoNInftyToTransferOrder` is full and
  faithful for every group `G`).
-/

public section

namespace CategoryTheory

universe u

section GraphOrbitLift

variable {G : Type u} [Group G]

private lemma isWeakHomotopyEquivalence_of_isEmpty {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [IsEmpty X] [IsEmpty Y] (f : C(X, Y)) :
    f.IsWeakHomotopyEquivalence :=
  ⟨fun y ↦ IsEmpty.elim ‹IsEmpty Y› y, fun _ x ↦ IsEmpty.elim ‹IsEmpty X› x⟩

private lemma exists_perm_of_mem_fst {I : Type} {Γ : Subgroup (G × Equiv.Perm I)} {h : G}
    (hh : h ∈ Γ.map (MonoidHom.fst G (Equiv.Perm I))) :
    ∃ σ : Equiv.Perm I, (h, σ) ∈ Γ := by
  rcases Subgroup.mem_map.mp hh with ⟨⟨g, σ⟩, hmem, hg⟩
  exact ⟨σ, (hg : g = h) ▸ hmem⟩

private noncomputable def graphHomOfFree {I : Type} (Γ : Subgroup (G × Equiv.Perm I))
    (hgraph : ∀ σ : Equiv.Perm I, ((1 : G), σ) ∈ Γ → σ = 1) :
    Γ.map (MonoidHom.fst G (Equiv.Perm I)) →* Equiv.Perm I :=
  let H := Γ.map (MonoidHom.fst G (Equiv.Perm I))
  let toFun : H → Equiv.Perm I := fun h ↦ Classical.choose (exists_perm_of_mem_fst h.2)
  have hspec : ∀ h : H, (h.1, toFun h) ∈ Γ :=
    fun h ↦ Classical.choose_spec (exists_perm_of_mem_fst h.2)
  have huniq : ∀ {h : H} {σ : Equiv.Perm I}, (h.1, σ) ∈ Γ → σ = toFun h := by
    intro h σ hmem
    have hdiv : ((h.1, toFun h)⁻¹ * (h.1, σ)) ∈ Γ := Γ.mul_mem (Γ.inv_mem (hspec h)) hmem
    have h1 : (h.1, toFun h)⁻¹ * (h.1, σ) = ((1 : G), (toFun h)⁻¹ * σ) :=
      _root_.Prod.ext (inv_mul_cancel h.1) rfl
    rw [h1] at hdiv
    exact (inv_mul_eq_one.mp (hgraph _ hdiv)).symm
  { toFun := toFun
    map_one' := (huniq Γ.one_mem).symm
    map_mul' := fun h₁ h₂ ↦ (huniq (Γ.mul_mem (hspec h₁) (hspec h₂))).symm }

private lemma graphHomOfFree_spec {I : Type} (Γ : Subgroup (G × Equiv.Perm I))
    (hgraph : ∀ σ : Equiv.Perm I, ((1 : G), σ) ∈ Γ → σ = 1)
    (h : Γ.map (MonoidHom.fst G (Equiv.Perm I))) :
    (h.1, graphHomOfFree Γ hgraph h) ∈ Γ :=
  Classical.choose_spec (exists_perm_of_mem_fst h.2)

private lemma graphHomOfFree_eq_of_mem {I : Type} {Γ : Subgroup (G × Equiv.Perm I)}
    (hgraph : ∀ σ : Equiv.Perm I, ((1 : G), σ) ∈ Γ → σ = 1)
    {g : G} {σ : Equiv.Perm I} (hmem : (g, σ) ∈ Γ)
    (hg : g ∈ Γ.map (MonoidHom.fst G (Equiv.Perm I)) :=
      Subgroup.mem_map.mpr ⟨(g, σ), hmem, rfl⟩) :
    graphHomOfFree Γ hgraph ⟨g, hg⟩ = σ := by
  have hspec := graphHomOfFree_spec Γ hgraph ⟨g, hg⟩
  have hdiv : (g, graphHomOfFree Γ hgraph ⟨g, hg⟩)⁻¹ * (g, σ) ∈ Γ :=
    Γ.mul_mem (Γ.inv_mem hspec) hmem
  have h1 : (g, graphHomOfFree Γ hgraph ⟨g, hg⟩)⁻¹ * (g, σ) =
      ((1 : G), (graphHomOfFree Γ hgraph ⟨g, hg⟩)⁻¹ * σ) :=
    _root_.Prod.ext (inv_mul_cancel g) rfl
  rw [h1] at hdiv
  exact inv_mul_eq_one.mp (hgraph _ hdiv)

private lemma exists_smul_eq_of_orbitRel_eq {H : Type u} [Group H] {I : Type} [MulAction H I]
    {i j : I}
    (h : _root_.Quotient.mk (MulAction.orbitRel H I) i =
      _root_.Quotient.mk (MulAction.orbitRel H I) j) :
    ∃ a : H, a • j = i := by
  rcases _root_.Quotient.exact h with ⟨a, ha⟩
  exact ⟨a, ha⟩

private lemma orbit_mk_smul {H : Type u} [Group H] {I : Type} [MulAction H I] (a : H) (i : I) :
    _root_.Quotient.mk (MulAction.orbitRel H I) (a • i) =
      _root_.Quotient.mk (MulAction.orbitRel H I) i :=
  _root_.Quotient.sound ⟨a, rfl⟩

private noncomputable def orbitQuotientEquiv {H : Subgroup G} {I : Type}
    (ρ : H →* Equiv.Perm I) (q : @MulAction.orbitRel.Quotient H I _ (MulAction.compHom I ρ)) :
    let _ : MulAction H I := MulAction.compHom I ρ
    let r : I := _root_.Quotient.out q
    let K : Subgroup G := Subgroup.map H.subtype (MulAction.stabilizer H r)
    (H ⧸ K.subgroupOf H) ≃ { i : I // _root_.Quotient.mk (MulAction.orbitRel H I) i = q } := by
  classical
  let _ : MulAction H I := MulAction.compHom I ρ
  let r : I := _root_.Quotient.out q
  have hr : _root_.Quotient.mk (MulAction.orbitRel H I) r = q := _root_.Quotient.out_eq q
  let K : Subgroup G := Subgroup.map H.subtype (MulAction.stabilizer H r)
  have hstab : ∀ x y : H, (x⁻¹ * y ∈ K.subgroupOf H) ↔ x • r = y • r := by
    intro x y
    rw [Subgroup.mem_subgroupOf]
    change (∃ z ∈ MulAction.stabilizer H r, (z : G) = (x⁻¹ * y : H)) ↔ x • r = y • r
    refine ⟨?_, fun hxy ↦ ⟨x⁻¹ * y, ?_, rfl⟩⟩
    · rintro ⟨z, hz, hzx⟩
      have hzx' : z = x⁻¹ * y := Subtype.ext hzx
      rw [hzx'] at hz
      have h1 : (x⁻¹ * y) • r = r := hz
      calc
        x • r = x • ((x⁻¹ * y) • r) := congrArg (x • ·) h1.symm
        _ = (x * (x⁻¹ * y)) • r := (mul_smul x (x⁻¹ * y) r).symm
        _ = y • r := by rw [mul_inv_cancel_left]
    · change (x⁻¹ * y) • r = r
      rw [mul_smul, inv_smul_eq_iff, hxy]
  refine
    { toFun := fun c ↦ _root_.Quotient.liftOn' c
        (fun h ↦ ⟨h • r, (orbit_mk_smul h r).trans hr⟩)
        fun x y hrel ↦ Subtype.ext ((hstab x y).mp (QuotientGroup.leftRel_apply.mp hrel))
      invFun := fun ⟨i, hi⟩ ↦
        QuotientGroup.mk (Classical.choose (exists_smul_eq_of_orbitRel_eq (hi.trans hr.symm)))
      left_inv := fun c ↦ _root_.Quotient.inductionOn' c fun x ↦ by
        refine QuotientGroup.eq.mpr ((hstab _ x).mpr ?_)
        exact Classical.choose_spec
          (exists_smul_eq_of_orbitRel_eq (((orbit_mk_smul x r).trans hr).trans hr.symm))
      right_inv := fun ⟨i, hi⟩ ↦ Subtype.ext <|
        Classical.choose_spec (exists_smul_eq_of_orbitRel_eq (hi.trans hr.symm)) }

private lemma orbitQuotientEquiv_smul {H : Subgroup G} {I : Type}
    (ρ : H →* Equiv.Perm I) (q : @MulAction.orbitRel.Quotient H I _ (MulAction.compHom I ρ))
    (h : H) (c : H ⧸ (Subgroup.map H.subtype
      (@MulAction.stabilizer H I _ (MulAction.compHom I ρ)
        (_root_.Quotient.out q))).subgroupOf H) :
    let _ : MulAction H I := MulAction.compHom I ρ
    (orbitQuotientEquiv ρ q (h • c)).1 = ρ h (orbitQuotientEquiv ρ q c).1 := by
  let _ : MulAction H I := MulAction.compHom I ρ
  refine _root_.Quotient.inductionOn' c fun x ↦ ?_
  change (h * x) • (_root_.Quotient.out q : I) = h • (x • (_root_.Quotient.out q : I))
  exact mul_smul h x (_root_.Quotient.out q)

private lemma nonempty_fixedPoints_target_of_le (O₁ O₂ : NInftyOperad G)
    (hle : O₁.toSubgroupTransferOrder ≤ O₂.toSubgroupTransferOrder)
    {I : Type} [Finite I] (Γ : Subgroup (G × Equiv.Perm I))
    (h₁ : Nonempty (MulAction.fixedPoints Γ (O₁.Op I))) :
    Nonempty (MulAction.fixedPoints Γ (O₂.Op I)) := by
  classical
  rcases h₁ with ⟨θ₁, hθ₁⟩
  have hgraph : ∀ σ : Equiv.Perm I, ((1 : G), σ) ∈ Γ → σ = 1 := by
    intro σ hmem
    have hfix := hθ₁ ⟨((1 : G), σ), hmem⟩
    change ((1 : G), σ) • θ₁ = θ₁ at hfix
    rw [TopGOperad.prod_mk_smul, one_smul] at hfix
    exact inv_eq_one.mp (O₁.isFreeSymmetric.eq_one_of_reindex_eq σ⁻¹ θ₁ hfix)
  let H : Subgroup G := Γ.map (MonoidHom.fst G (Equiv.Perm I))
  let ρ : H →* Equiv.Perm I := graphHomOfFree Γ hgraph
  let _ : MulAction H I := MulAction.compHom I ρ
  let mkQ : I → MulAction.orbitRel.Quotient H I := _root_.Quotient.mk (MulAction.orbitRel H I)
  have hQfin : Finite (MulAction.orbitRel.Quotient H I) :=
    Finite.of_surjective mkQ _root_.Quotient.mk_surjective
  let Orb (q : MulAction.orbitRel.Quotient H I) : Type := { i : I // mkQ i = q }
  have hOrbfin : ∀ q, Finite (Orb q) := fun _ ↦ Subtype.finite
  let ψ_exists : ∀ q : MulAction.orbitRel.Quotient H I,
      Nonempty (MulAction.fixedPoints
        (cosetGraphSubgroupEquiv (orbitQuotientEquiv ρ q)) (O₂.Op (Orb q))) := by
    intro q
    let r : I := _root_.Quotient.out q
    let K : Subgroup G := Subgroup.map H.subtype (MulAction.stabilizer H r)
    have hKH : K ≤ H := by
      rintro x ⟨h, _, rfl⟩
      exact h.2
    let e_q := orbitQuotientEquiv ρ q
    let J : I → Type := fun i ↦ { _u : PUnit.{1} // mkQ i = q }
    have hJfin : ∀ i : I, Finite (J i) := fun _ ↦ inferInstance
    let σEquiv : Orb q ≃ Σ i : I, J i :=
      { toFun := fun ⟨i, hi⟩ ↦ ⟨i, ⟨PUnit.unit, hi⟩⟩
        invFun := fun ⟨i, ⟨_, hi⟩⟩ ↦ ⟨i, hi⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    obtain ⟨θ₀, hθ₀⟩ := O₁.nonempty_fixedPoints_group (I := PEmpty)
    let φ : ∀ i : I, O₁.Op (J i) := fun i ↦
      if hi : mkQ i = q then
        O₁.toTopGOperad.reindex ⟨fun _ ↦ PUnit.unit, fun _ ↦ ⟨PUnit.unit, hi⟩,
          fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩ O₁.toTopGOperad.unit
      else
        O₁.toTopGOperad.reindex ⟨fun x ↦ absurd x.2 hi, PEmpty.elim,
          fun x ↦ absurd x.2 hi, fun x ↦ PEmpty.elim x⟩ θ₀
    let θ_q : O₁.Op (Orb q) := O₁.toTopGOperad.reindex σEquiv (O₁.toTopGOperad.comp θ₁ φ)
    have hθ_q : θ_q ∈ MulAction.fixedPoints (cosetGraphSubgroupEquiv e_q) (O₁.Op (Orb q)) := by
      rintro ⟨⟨g, σ_q⟩, hmem⟩
      rcases (mem_cosetGraphSubgroupEquiv_iff e_q (g, σ_q)).mp hmem with ⟨h, hg, hσ_q⟩
      dsimp only at hg hσ_q
      subst hg
      let σ : Equiv.Perm I := ρ h
      have hsmul_θ₁ : h.1 • θ₁ = O₁.toTopGOperad.reindex σ θ₁ := by
        have hfix := hθ₁ ⟨(h.1, σ), graphHomOfFree_spec Γ hgraph h⟩
        change (h.1, σ) • θ₁ = θ₁ at hfix
        rw [TopGOperad.prod_mk_smul] at hfix
        have hre := congrArg (O₁.toTopGOperad.reindex σ) hfix
        rw [← O₁.toTopGOperad.smul_reindex, Equiv.Perm.inv_def,
          O₁.toTopGOperad.toOperad.reindex_reindex_symm] at hre
        exact hre
      have hmk_iff : ∀ i : I, mkQ (σ i) = q ↔ mkQ i = q := fun i ↦ by
        have hmk : mkQ (σ i) = mkQ i := orbit_mk_smul h i
        rw [hmk]
      let τ : ∀ i : I, J i ≃ J (σ i) := fun i ↦
        { toFun := fun ⟨_, hi⟩ ↦ ⟨PUnit.unit, (hmk_iff i).mpr hi⟩
          invFun := fun ⟨_, hi⟩ ↦ ⟨PUnit.unit, (hmk_iff i).mp hi⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      have hσ_eq : σEquiv.trans (Equiv.sigmaCongr σ τ) = σ_q.trans σEquiv := by
        ext ⟨i, hi⟩
        have happ := orbitQuotientEquiv_smul ρ q h (e_q.symm ⟨i, hi⟩)
        rw [e_q.apply_symm_apply] at happ
        have hσq_val : (σ_q ⟨i, hi⟩).1 = σ i := by
          rw [← hσ_q]
          exact happ
        exact hσq_val.symm
      have hsmul_φ : ∀ i : I, h.1 • φ i = O₁.toTopGOperad.reindex (τ i) (φ (σ i)) := by
        intro i
        by_cases hi : mkQ i = q
        · have hsi : mkQ (σ i) = q := (hmk_iff i).mpr hi
          dsimp only [φ]
          simp only [hi, hsi, ↓reduceDIte]
          rw [O₁.toTopGOperad.smul_reindex, O₁.toTopGOperad.smul_unit,
            ← O₁.toTopGOperad.toOperad.reindex_trans]
        · have hsni : ¬ mkQ (σ i) = q := fun h ↦ hi ((hmk_iff i).mp h)
          dsimp only [φ]
          simp only [hi, hsni, ↓reduceDIte]
          rw [O₁.toTopGOperad.smul_reindex, hθ₀ h.1,
            ← O₁.toTopGOperad.toOperad.reindex_trans]
          exact O₁.toTopGOperad.toOperad.reindex_congr (fun x ↦ absurd x.2 hi) θ₀
      have hsmul_θq : h.1 • θ_q = O₁.toTopGOperad.reindex σ_q θ_q := by
        dsimp only [θ_q]
        rw [O₁.toTopGOperad.smul_reindex, O₁.toTopGOperad.smul_comp, hsmul_θ₁]
        simp_rw [hsmul_φ]
        rw [O₁.toTopGOperad.toOperad.reindex_comp_reindex,
          ← O₁.toTopGOperad.toOperad.reindex_trans, hσ_eq,
          O₁.toTopGOperad.toOperad.reindex_trans]
      change (h.1, σ_q) • θ_q = θ_q
      rw [TopGOperad.prod_mk_smul, O₁.toTopGOperad.smul_reindex, hsmul_θq, Equiv.Perm.inv_def,
        O₁.toTopGOperad.toOperad.reindex_symm_reindex]
    have hrel₁ : O₁.toSubgroupTransferOrder.rel K H :=
      (O₁.toSubgroupTransferOrder_rel_iff_equiv e_q).mpr ⟨hKH, ⟨⟨θ_q, hθ_q⟩⟩⟩
    exact ((O₂.toSubgroupTransferOrder_rel_iff_equiv e_q).mp (hle hrel₁)).2
  let ψ : ∀ q : MulAction.orbitRel.Quotient H I,
      MulAction.fixedPoints (cosetGraphSubgroupEquiv (orbitQuotientEquiv ρ q)) (O₂.Op (Orb q)) :=
    fun q ↦ Classical.choice (ψ_exists q)
  obtain ⟨θ₂_outer, hθ₂_outer⟩ :=
    O₂.nonempty_fixedPoints_group (I := MulAction.orbitRel.Quotient H I)
  let e_total : I ≃ Σ q : MulAction.orbitRel.Quotient H I, Orb q :=
    { toFun := fun i ↦ ⟨mkQ i, ⟨i, rfl⟩⟩
      invFun := fun ⟨_, ⟨i, _⟩⟩ ↦ i
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨q, ⟨i, rfl⟩⟩
        rfl }
  let θ₂ : O₂.Op I := O₂.toTopGOperad.reindex e_total
    (O₂.toTopGOperad.comp θ₂_outer (fun q ↦ (ψ q).1))
  refine ⟨⟨θ₂, fun ⟨⟨g, σ⟩, hmem⟩ ↦ ?_⟩⟩
  have hg : g ∈ H := Subgroup.mem_map.mpr ⟨(g, σ), hmem, rfl⟩
  let h : H := ⟨g, hg⟩
  have hσ : σ = ρ h := (graphHomOfFree_eq_of_mem hgraph hmem hg).symm
  let τ : ∀ q : MulAction.orbitRel.Quotient H I, Equiv.Perm (Orb q) := fun q ↦
    Equiv.permCongr (orbitQuotientEquiv ρ q)
      (MulAction.toPermHom H (H ⧸ (Subgroup.map H.subtype
        (MulAction.stabilizer H (_root_.Quotient.out q))).subgroupOf H) h)
  have hsmul_ψ : ∀ q : MulAction.orbitRel.Quotient H I,
      g • (ψ q).1 = O₂.toTopGOperad.reindex (τ q) (ψ q).1 := by
    intro q
    have hfix := (ψ q).2 ⟨(g, τ q),
      (mem_cosetGraphSubgroupEquiv_iff (orbitQuotientEquiv ρ q) _).mpr ⟨h, rfl, rfl⟩⟩
    change (g, τ q) • (ψ q).1 = (ψ q).1 at hfix
    rw [TopGOperad.prod_mk_smul] at hfix
    have hre := congrArg (O₂.toTopGOperad.reindex (τ q)) hfix
    rw [← O₂.toTopGOperad.smul_reindex, Equiv.Perm.inv_def,
      O₂.toTopGOperad.toOperad.reindex_reindex_symm] at hre
    exact hre
  have hcomp_equiv : e_total.trans (Equiv.sigmaCongr (Equiv.refl _) τ) = σ.trans e_total := by
    ext i
    · change mkQ i = mkQ (σ i)
      rw [hσ]
      exact (orbit_mk_smul h i).symm
    · have happ :=
        orbitQuotientEquiv_smul ρ (mkQ i) h ((orbitQuotientEquiv ρ (mkQ i)).symm ⟨i, rfl⟩)
      rw [(orbitQuotientEquiv ρ (mkQ i)).apply_symm_apply] at happ
      have hσ_val : ((τ (mkQ i)) ⟨i, rfl⟩).1 = σ i := by
        rw [hσ]
        exact happ
      exact hσ_val
  have hsmul_θ₂ : g • θ₂ = O₂.toTopGOperad.reindex σ θ₂ := by
    have hθ₂' : g • θ₂_outer = O₂.toTopGOperad.reindex (Equiv.refl _) θ₂_outer :=
      (hθ₂_outer g).trans (O₂.toTopGOperad.toOperad.reindex_refl θ₂_outer).symm
    have hrc := O₂.toTopGOperad.toOperad.reindex_comp_reindex (Equiv.refl _) τ θ₂_outer
      fun q ↦ (ψ q).1
    dsimp only [Equiv.refl_apply] at hrc
    dsimp only [θ₂]
    rw [O₂.toTopGOperad.smul_reindex, O₂.toTopGOperad.smul_comp, hθ₂']
    simp_rw [hsmul_ψ]
    rw [hrc, ← O₂.toTopGOperad.toOperad.reindex_trans, hcomp_equiv,
      O₂.toTopGOperad.toOperad.reindex_trans]
  change (g, σ) • θ₂ = θ₂
  rw [TopGOperad.prod_mk_smul, O₂.toTopGOperad.smul_reindex, hsmul_θ₂, Equiv.Perm.inv_def,
    O₂.toTopGOperad.toOperad.reindex_symm_reindex]

end GraphOrbitLift

section HadamardWeakEquivalences

variable {G : Type u} [Group G]

/-- Whenever `O₁.toSubgroupTransferOrder ≤ O₂.toSubgroupTransferOrder`, the first Hadamard
projection `NInftyOperad.hadamardFst O₁ O₂ : hadamard O₁ O₂ ⟶ O₁` is a weak equivalence of
`N_∞`-operads. -/
theorem NInftyOperad.isWeakEquivalence_hadamardFst_of_le {O₁ O₂ : NInftyOperad G}
    (hle : O₁.toSubgroupTransferOrder ≤ O₂.toSubgroupTransferOrder) :
    NInftyOperad.IsWeakEquivalence (NInftyOperad.hadamardFst O₁ O₂) := fun {I} _ Γ ↦ by
  let e := NInftyOperad.hadamardFixedPointsHomeomorph O₁ O₂ I Γ
  by_cases hne₁ : Nonempty (MulAction.fixedPoints Γ (O₁.Op I))
  · have hne₂ : Nonempty (MulAction.fixedPoints Γ (O₂.Op I)) :=
      nonempty_fixedPoints_target_of_le O₁ O₂ hle Γ hne₁
    have hc₁ : ContractibleSpace (MulAction.fixedPoints Γ (O₁.Op I)) :=
      (O₁.empty_or_contractible_fixedPoints Γ).resolve_left (not_isEmpty_iff.mpr hne₁)
    have hc₂ : ContractibleSpace (MulAction.fixedPoints Γ (O₂.Op I)) :=
      (O₂.empty_or_contractible_fixedPoints Γ).resolve_left (not_isEmpty_iff.mpr hne₂)
    have : ContractibleSpace (MulAction.fixedPoints Γ ((NInftyOperad.hadamard O₁ O₂).Op I)) :=
      e.contractibleSpace_iff.mpr inferInstance
    exact ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace _
  · have he₁ : IsEmpty (MulAction.fixedPoints Γ (O₁.Op I)) := not_nonempty_iff.mp hne₁
    have : IsEmpty (MulAction.fixedPoints Γ ((NInftyOperad.hadamard O₁ O₂).Op I)) :=
      ⟨fun x ↦ he₁.false (e x).1⟩
    exact isWeakHomotopyEquivalence_of_isEmpty _

/-- Canonical homotopy-category morphism `(hoFunctor G).obj O₁ ⟶ (hoFunctor G).obj O₂` induced
by `O₁.toSubgroupTransferOrder ≤ O₂.toSubgroupTransferOrder` via the Hadamard span
`O₁ ← hadamard O₁ O₂ → O₂`. -/
noncomputable def hoNInftyCanonicalHom {O₁ O₂ : NInftyOperad G}
    (hle : O₁.toSubgroupTransferOrder ≤ O₂.toSubgroupTransferOrder) :
    (hoFunctor G).obj O₁ ⟶ (hoFunctor G).obj O₂ :=
  have : IsIso ((hoFunctor G).map (NInftyOperad.hadamardFst O₁ O₂)) :=
    isIso_hoFunctor_map_of_isWeakEquivalence
      (NInftyOperad.isWeakEquivalence_hadamardFst_of_le hle)
  inv ((hoFunctor G).map (NInftyOperad.hadamardFst O₁ O₂)) ≫
    (hoFunctor G).map (NInftyOperad.hadamardSnd O₁ O₂)

/-- Every morphism `f : O₁ ⟶ O₂` in `NInftyOperad G` maps under `hoFunctor G` to the canonical
Hadamard-span morphism `hoNInftyCanonicalHom`. -/
theorem hoFunctor_map_eq_canonicalHom {O₁ O₂ : NInftyOperad G} (f : O₁ ⟶ O₂) :
    (hoFunctor G).map f =
      hoNInftyCanonicalHom
        (NInftyOperad.toSubgroupTransferOrder_mono_of_hom f) := by
  let hle := NInftyOperad.toSubgroupTransferOrder_mono_of_hom f
  have : IsIso ((hoFunctor G).map (NInftyOperad.hadamardFst O₁ O₂)) :=
    isIso_hoFunctor_map_of_isWeakEquivalence
      (NInftyOperad.isWeakEquivalence_hadamardFst_of_le hle)
  let g : O₁ ⟶ NInftyOperad.hadamard O₁ O₂ := NInftyOperad.hadamardLift (𝟙 O₁) f
  have hfst : (hoFunctor G).map g ≫ (hoFunctor G).map (NInftyOperad.hadamardFst O₁ O₂) =
      𝟙 ((hoFunctor G).obj O₁) := by
    rw [← (hoFunctor G).map_comp, NInftyOperad.hadamardLift_fst, (hoFunctor G).map_id]
  have hsnd : (hoFunctor G).map g ≫ (hoFunctor G).map (NInftyOperad.hadamardSnd O₁ O₂) =
      (hoFunctor G).map f := by
    rw [← (hoFunctor G).map_comp, NInftyOperad.hadamardLift_snd]
  have hg : (hoFunctor G).map g = inv ((hoFunctor G).map (NInftyOperad.hadamardFst O₁ O₂)) := by
    rw [← Category.comp_id ((hoFunctor G).map g),
      ← IsIso.hom_inv_id ((hoFunctor G).map (NInftyOperad.hadamardFst O₁ O₂)),
      ← Category.assoc, hfst, Category.id_comp]
  rw [← hsnd, hg]
  rfl

/-- Any two parallel morphisms `f₁, f₂ : O₁ ⟶ O₂` in `NInftyOperad G` induce the same morphism in
`HoNInftyOperad G`. -/
theorem NInftyOperad.hoFunctor_map_eq {O₁ O₂ : NInftyOperad G} (f₁ f₂ : O₁ ⟶ O₂) :
    (hoFunctor G).map f₁ = (hoFunctor G).map f₂ :=
  (hoFunctor_map_eq_canonicalHom f₁).trans (hoFunctor_map_eq_canonicalHom f₂).symm

/-- For reflexive inequality `O.toSubgroupTransferOrder ≤ O.toSubgroupTransferOrder`, the
canonical Hadamard-span morphism equals `𝟙 ((hoFunctor G).obj O)`. -/
@[simp]
theorem hoNInftyCanonicalHom_refl (O : NInftyOperad G) :
    hoNInftyCanonicalHom (le_refl O.toSubgroupTransferOrder) =
      𝟙 ((hoFunctor G).obj O) := by
  simpa only [Functor.map_id] using (hoFunctor_map_eq_canonicalHom (𝟙 O)).symm

/-- Composition compatibility for `hoNInftyCanonicalHom` along a triple
`O₁.toSubgroupTransferOrder ≤ O₂.toSubgroupTransferOrder ≤ O₃.toSubgroupTransferOrder`, proved via
the iterated Hadamard product `(O₁.hadamard O₂).hadamard O₃`. -/
theorem hoNInftyCanonicalHom_comp {O₁ O₂ O₃ : NInftyOperad G}
    (h₁₂ : O₁.toSubgroupTransferOrder ≤ O₂.toSubgroupTransferOrder)
    (h₂₃ : O₂.toSubgroupTransferOrder ≤ O₃.toSubgroupTransferOrder) :
    hoNInftyCanonicalHom h₁₂ ≫ hoNInftyCanonicalHom h₂₃ =
      hoNInftyCanonicalHom (h₁₂.trans h₂₃) := by
  let O₁₂ := NInftyOperad.hadamard O₁ O₂
  let T := NInftyOperad.hadamard O₁₂ O₃
  let p₁₂ : T ⟶ O₁₂ := NInftyOperad.hadamardFst O₁₂ O₃
  let π₁ : T ⟶ O₁ := p₁₂ ≫ NInftyOperad.hadamardFst O₁ O₂
  let π₂ : T ⟶ O₂ := p₁₂ ≫ NInftyOperad.hadamardSnd O₁ O₂
  let π₃ : T ⟶ O₃ := NInftyOperad.hadamardSnd O₁₂ O₃
  have hO₁₂_O₃ : O₁₂.toSubgroupTransferOrder ≤ O₃.toSubgroupTransferOrder :=
    ((NInftyOperad.toSubgroupTransferOrder_mono_of_hom
      (NInftyOperad.hadamardFst O₁ O₂)).trans h₁₂).trans h₂₃
  have : IsIso ((hoFunctor G).map (NInftyOperad.hadamardFst O₁ O₂)) :=
    isIso_hoFunctor_map_of_isWeakEquivalence
      (NInftyOperad.isWeakEquivalence_hadamardFst_of_le h₁₂)
  have : IsIso ((hoFunctor G).map p₁₂) :=
    isIso_hoFunctor_map_of_isWeakEquivalence
      (NInftyOperad.isWeakEquivalence_hadamardFst_of_le hO₁₂_O₃)
  have : IsIso ((hoFunctor G).map π₁) := by
    rw [show π₁ = p₁₂ ≫ NInftyOperad.hadamardFst O₁ O₂ from rfl, (hoFunctor G).map_comp]
    infer_instance
  have hπ₁₂ : (hoFunctor G).map π₁ ≫ hoNInftyCanonicalHom h₁₂ =
      (hoFunctor G).map π₂ := by
    dsimp only [π₁, π₂, hoNInftyCanonicalHom]
    rw [(hoFunctor G).map_comp, (hoFunctor G).map_comp, Category.assoc,
      IsIso.hom_inv_id_assoc]
  have hπ₂₃ : (hoFunctor G).map π₂ ≫ hoNInftyCanonicalHom h₂₃ =
      (hoFunctor G).map π₃ := by
    let q₂₃ : T ⟶ NInftyOperad.hadamard O₂ O₃ := NInftyOperad.hadamardLift π₂ π₃
    have hq₂ : q₂₃ ≫ NInftyOperad.hadamardFst O₂ O₃ = π₂ :=
      NInftyOperad.hadamardLift_fst π₂ π₃
    have hq₃ : q₂₃ ≫ NInftyOperad.hadamardSnd O₂ O₃ = π₃ :=
      NInftyOperad.hadamardLift_snd π₂ π₃
    have : IsIso ((hoFunctor G).map (NInftyOperad.hadamardFst O₂ O₃)) :=
      isIso_hoFunctor_map_of_isWeakEquivalence
        (NInftyOperad.isWeakEquivalence_hadamardFst_of_le h₂₃)
    rw [← hq₂, ← hq₃, (hoFunctor G).map_comp, (hoFunctor G).map_comp, Category.assoc]
    dsimp only [hoNInftyCanonicalHom]
    rw [IsIso.hom_inv_id_assoc]
  have hπ₁₃ : (hoFunctor G).map π₁ ≫ hoNInftyCanonicalHom (h₁₂.trans h₂₃) =
      (hoFunctor G).map π₃ := by
    let q₁₃ : T ⟶ NInftyOperad.hadamard O₁ O₃ := NInftyOperad.hadamardLift π₁ π₃
    have hq₁ : q₁₃ ≫ NInftyOperad.hadamardFst O₁ O₃ = π₁ :=
      NInftyOperad.hadamardLift_fst π₁ π₃
    have hq₃ : q₁₃ ≫ NInftyOperad.hadamardSnd O₁ O₃ = π₃ :=
      NInftyOperad.hadamardLift_snd π₁ π₃
    have : IsIso ((hoFunctor G).map (NInftyOperad.hadamardFst O₁ O₃)) :=
      isIso_hoFunctor_map_of_isWeakEquivalence
        (NInftyOperad.isWeakEquivalence_hadamardFst_of_le (h₁₂.trans h₂₃))
    rw [← hq₁, ← hq₃, (hoFunctor G).map_comp, (hoFunctor G).map_comp, Category.assoc]
    dsimp only [hoNInftyCanonicalHom]
    rw [IsIso.hom_inv_id_assoc]
  rw [← cancel_epi ((hoFunctor G).map π₁), ← Category.assoc, hπ₁₂, hπ₂₃, hπ₁₃]

/-- Applying `hoNInftyToTransferOrder G` to `hoNInftyCanonicalHom hle` recovers
`homOfLE hle`. -/
@[simp]
theorem hoNInftyToTransferOrder_map_canonicalHom {O₁ O₂ : NInftyOperad G}
    (hle : O₁.toSubgroupTransferOrder ≤ O₂.toSubgroupTransferOrder) :
    (hoNInftyToTransferOrder G).map (hoNInftyCanonicalHom hle) = homOfLE hle :=
  Subsingleton.elim _ _

end HadamardWeakEquivalences

section FullAndFaithful

private noncomputable def hoUnObj {G : Type u} [Group G] (X : HoNInftyOperad G) :
    NInftyOperad G :=
  (Localization.Construction.objEquiv (NInftyOperad.weakEquivalences G)).symm X

private lemma hoFunctor_hoUnObj {G : Type u} [Group G] (X : HoNInftyOperad G) :
    (hoFunctor G).obj (hoUnObj X) = X :=
  (Localization.Construction.objEquiv (NInftyOperad.weakEquivalences G)).right_inv X

private lemma hoUnObj_hoFunctor {G : Type u} [Group G] (O : NInftyOperad G) :
    hoUnObj ((hoFunctor G).obj O) = O :=
  (Localization.Construction.objEquiv (NInftyOperad.weakEquivalences G)).left_inv O

private lemma hoNInftyToTransferOrder_obj_eq {G : Type u} [Group G] (X : HoNInftyOperad G) :
    (hoNInftyToTransferOrder G).obj X = (hoUnObj X).toSubgroupTransferOrder := by
  conv_lhs => rw [← hoFunctor_hoUnObj X]
  exact hoNInftyToTransferOrder_obj_hoFunctor G (hoUnObj X)

private noncomputable def hoCanonicalHom {G : Type u} [Group G] {X Y : HoNInftyOperad G}
    (hle : (hoUnObj X).toSubgroupTransferOrder ≤ (hoUnObj Y).toSubgroupTransferOrder) :
    X ⟶ Y :=
  (eqToIso (hoFunctor_hoUnObj X)).inv ≫ hoNInftyCanonicalHom hle ≫
    (eqToIso (hoFunctor_hoUnObj Y)).hom

private lemma eqToHom_canonicalHom_eq {G : Type u} [Group G]
    {A₁ A₂ B₁ B₂ : NInftyOperad G} (hA : A₁ = A₂) (hB : B₁ = B₂)
    (h₁ : A₁.toSubgroupTransferOrder ≤ B₁.toSubgroupTransferOrder)
    (h₂ : A₂.toSubgroupTransferOrder ≤ B₂.toSubgroupTransferOrder) :
    eqToHom (congrArg (hoFunctor G).obj hA.symm) ≫ hoNInftyCanonicalHom h₁ ≫
      eqToHom (congrArg (hoFunctor G).obj hB) = hoNInftyCanonicalHom h₂ := by
  subst hA; subst hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma hoCanonicalHom_hoFunctor {G : Type u} [Group G] {O₁ O₂ : NInftyOperad G}
    (hle : (hoUnObj ((hoFunctor G).obj O₁)).toSubgroupTransferOrder ≤
      (hoUnObj ((hoFunctor G).obj O₂)).toSubgroupTransferOrder)
    (hle' : O₁.toSubgroupTransferOrder ≤ O₂.toSubgroupTransferOrder) :
    hoCanonicalHom hle = hoNInftyCanonicalHom hle' := by
  dsimp only [hoCanonicalHom]
  have h1 : hoUnObj ((hoFunctor G).obj O₁) = O₁ := hoUnObj_hoFunctor O₁
  have h2 : hoUnObj ((hoFunctor G).obj O₂) = O₂ := hoUnObj_hoFunctor O₂
  have hinv : (eqToIso (hoFunctor_hoUnObj ((hoFunctor G).obj O₁))).inv =
      eqToHom (congrArg (hoFunctor G).obj h1.symm) := rfl
  have hhom : (eqToIso (hoFunctor_hoUnObj ((hoFunctor G).obj O₂))).hom =
      eqToHom (congrArg (hoFunctor G).obj h2) := rfl
  rw [hinv, hhom]
  exact eqToHom_canonicalHom_eq h1 h2 hle hle'

private lemma all_hom_eq_hoCanonicalHom {G : Type u} [Group G] {X Y : HoNInftyOperad G}
    (φ : X ⟶ Y) :
    ∃ hle : (hoUnObj X).toSubgroupTransferOrder ≤ (hoUnObj Y).toSubgroupTransferOrder,
      φ = hoCanonicalHom hle := by
  let P : MorphismProperty (HoNInftyOperad G) := fun A B ψ ↦
    ∃ hle : (hoUnObj A).toSubgroupTransferOrder ≤ (hoUnObj B).toSubgroupTransferOrder,
      ψ = hoCanonicalHom hle
  have hcomp : P.IsStableUnderComposition := by
    refine ⟨fun {A B C} f g ⟨hfle, hf⟩ ⟨hgle, hg⟩ ↦ ⟨hfle.trans hgle, ?_⟩⟩
    rw [hf, hg]
    dsimp only [hoCanonicalHom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (hoNInftyCanonicalHom hfle),
      hoNInftyCanonicalHom_comp]
  have htop : P = ⊤ :=
    Localization.Construction.morphismProperty_eq_top' P
      (fun {O₁ O₂} f ↦ by
        let hle' : O₁.toSubgroupTransferOrder ≤ O₂.toSubgroupTransferOrder :=
          NInftyOperad.toSubgroupTransferOrder_mono_of_hom f
        let hle : (hoUnObj ((hoFunctor G).obj O₁)).toSubgroupTransferOrder ≤
            (hoUnObj ((hoFunctor G).obj O₂)).toSubgroupTransferOrder := by
          rwa [hoUnObj_hoFunctor, hoUnObj_hoFunctor]
        refine ⟨hle, ?_⟩
        change (hoFunctor G).map f = hoCanonicalHom hle
        rw [hoCanonicalHom_hoFunctor hle hle']
        exact hoFunctor_map_eq_canonicalHom f)
      (fun {A B} e ⟨hle, he⟩ ↦ by
        have hBA : (hoUnObj B).toSubgroupTransferOrder ≤ (hoUnObj A).toSubgroupTransferOrder := by
          have he' := ((hoNInftyToTransferOrder G).mapIso e).symm.hom.le
          rwa [hoNInftyToTransferOrder_obj_eq, hoNInftyToTransferOrder_obj_eq] at he'
        refine ⟨hBA, ?_⟩
        have hcomp_id : e.hom ≫ hoCanonicalHom hBA = 𝟙 A := by
          rw [he]
          dsimp only [hoCanonicalHom]
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
          rw [← Category.assoc (hoNInftyCanonicalHom hle),
            hoNInftyCanonicalHom_comp]
          have hrefl : hoNInftyCanonicalHom
              (hle.trans hBA) = 𝟙 ((hoFunctor G).obj (hoUnObj A)) :=
            hoNInftyCanonicalHom_refl (hoUnObj A)
          rw [hrefl, Category.id_comp, Iso.inv_hom_id]
        calc
          e.inv = e.inv ≫ 𝟙 A := (Category.comp_id e.inv).symm
          _ = e.inv ≫ (e.hom ≫ hoCanonicalHom hBA) := by rw [hcomp_id]
          _ = (e.inv ≫ e.hom) ≫ hoCanonicalHom hBA := (Category.assoc _ _ _).symm
          _ = hoCanonicalHom hBA := by rw [e.inv_hom_id, Category.id_comp])
  have hmem : P φ := by
    rw [htop]
    trivial
  exact hmem

/-- For any group `G` and any two objects `X, Y : HoNInftyOperad G`, the hom-set `X ⟶ Y` is
always a subsingleton. -/
theorem hoNInftyOperad_hom_subsingleton_of_group (G : Type u) [Group G]
    (X Y : HoNInftyOperad G) :
    Subsingleton (X ⟶ Y) := by
  refine ⟨fun φ₁ φ₂ ↦ ?_⟩
  obtain ⟨hle₁, rfl⟩ := all_hom_eq_hoCanonicalHom φ₁
  obtain ⟨hle₂, rfl⟩ := all_hom_eq_hoCanonicalHom φ₂
  rfl

/-- For every group `G` (not necessarily finite), `hoNInftyToTransferOrder G : HoNInftyOperad G ⥤
SubgroupTransferOrder G` is faithful. -/
theorem faithful_hoNInftyToTransferOrder (G : Type u) [Group G] :
    (hoNInftyToTransferOrder G).Faithful :=
  ⟨fun {_ _ _ _} _ ↦ (hoNInftyOperad_hom_subsingleton_of_group G _ _).elim _ _⟩

/-- For every group `G` (not necessarily finite), `hoNInftyToTransferOrder G : HoNInftyOperad G ⥤
SubgroupTransferOrder G` is full. -/
theorem full_hoNInftyToTransferOrder (G : Type u) [Group G] :
    (hoNInftyToTransferOrder G).Full where
  map_surjective {X Y} f := by
    have hle : (hoUnObj X).toSubgroupTransferOrder ≤ (hoUnObj Y).toSubgroupTransferOrder := by
      have hf := f.le
      rwa [hoNInftyToTransferOrder_obj_eq, hoNInftyToTransferOrder_obj_eq] at hf
    exact ⟨hoCanonicalHom hle, Subsingleton.elim _ _⟩

end FullAndFaithful

end CategoryTheory
