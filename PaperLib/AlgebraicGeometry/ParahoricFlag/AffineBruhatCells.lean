module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.AffineTitsSystem
public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.GroupTheory.Coxeter.Bruhat
public import TauCeti.GroupTheory.Coxeter.Parabolic
public import TauCeti.GroupTheory.TitsSystem.Parabolic.DoubleCoset

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.GroupTheory.Coxeter.Geometric.Basic
import TauCeti.GroupTheory.TitsSystem.Bruhat.Length
import TauCeti.GroupTheory.TitsSystem.Bruhat.Uniqueness

/-!
# Affine Bruhat Cells, Flag Coset Bijections, and Double-Coset Representatives

This module establishes the explicit cellular decomposition and cardinality formulas for Bruhat
unions in the partial flag coset spaces `kottwitzKernel D k ⧸ P_J` of the affine Bruhat–Tits Tits
system `affineTitsSystem D k htame`, together with canonical minimal-length double-coset
representatives in an arbitrary Coxeter system:

1. **General Tits-system Bruhat decomposition**: for any Tits system `T` identified with a Coxeter
   system `cs` via `eT` and `eW`, `bruhatUnionSet T eT eW cs J w` partitions disjointly into the
   left coset cells `bruhatCellCoset T eT eW J u` indexed by `J`-minimal coset representatives
   `u ≤ cs.minimalCosetRep J w`.
2. **Affine cellular bijection**: by induction on `cs.length u` using
   `iwahoriAmb_factor_left_coeff` and `affineSimpleRep_inv_mul_rootElem_mul_mem`, each
   `J`-minimal Bruhat cell `bruhatCellCoset` of `affineTitsSystem D k htame` is in explicit
   bijection with the affine space `Fin (cs.length u) → k`.
3. **Bruhat union cardinalities**: for finite fields `k`, the cardinality of the affine Bruhat
   union equals `bruhatUnionCard (Nat.card k) cs J w = ∑_{u ∈ W^J, u ≤ w^J} q^{ℓ(u)}`, which is
   strictly monotone on `W^J` and satisfies `1` at length `0`, `1 + q` at length `1`, and `≥ q + 2`
   at length `≥ 2`. For infinite fields `k`, every positive-length Bruhat union is equinumerous
   with `k`.
4. **Minimal double-coset representatives (`minDoubleCosetRep`)**: selects a minimal-length
   element of each `(W_I, W_J)`-double coset depending only on the double coset, automatically
   `J`-minimal, coinciding with `cs.minimalCosetRep J` when `I = ∅`, and equal to `1` at `w = 1`.
-/

public section

open scoped Pointwise
open TauCeti Multiplicative

namespace AlgebraicGeometry.Parahoric

universe u v

/-! ### 1. General Tits-System Bruhat Unions and Coxeter Double-Coset Representatives -/

section GeneralTitsBruhat

variable {G B W : Type*} [Group G] [Group W] {M : CoxeterMatrix B}

/-- The Bruhat cell in the partial flag coset space `G ⧸ P_J` indexed by `u : W`. -/
def bruhatCellCoset (T : TauCeti.TitsSystem G) (eT : T.simple ≃ B) (eW : T.WeylGroup ≃* W)
    (J : Set B) (u : W) : Set (G ⧸ T.standardParabolic (eT ⁻¹' J)) :=
  {x | ∃ g : G, (g : G ⧸ T.standardParabolic (eT ⁻¹' J)) = x ∧
    g ∈ T.bruhatCell (eW.symm u) * (T.standardParabolic (eT ⁻¹' J) : Set G)}

theorem bruhatCellCoset_def (T : TauCeti.TitsSystem G) (eT : T.simple ≃ B) (eW : T.WeylGroup ≃* W)
    (J : Set B) (u : W) :
    bruhatCellCoset T eT eW J u =
      {x | ∃ g : G, (g : G ⧸ T.standardParabolic (eT ⁻¹' J)) = x ∧
        g ∈ T.bruhatCell (eW.symm u) * (T.standardParabolic (eT ⁻¹' J) : Set G)} := (rfl)

@[simp]
theorem mem_bruhatCellCoset_iff (T : TauCeti.TitsSystem G) (eT : T.simple ≃ B)
    (eW : T.WeylGroup ≃* W) (J : Set B) (u : W)
    (x : G ⧸ T.standardParabolic (eT ⁻¹' J)) :
    x ∈ bruhatCellCoset T eT eW J u ↔
      ∃ g : G, (g : G ⧸ T.standardParabolic (eT ⁻¹' J)) = x ∧
        g ∈ T.bruhatCell (eW.symm u) * (T.standardParabolic (eT ⁻¹' J) : Set G) := Iff.rfl

/-- The Bruhat union in `G ⧸ P_J` bounded by `w : W` (definitionally identical to
`titsBruhatUnion`). -/
def bruhatUnionSet (T : TauCeti.TitsSystem G) (eT : T.simple ≃ B) (eW : T.WeylGroup ≃* W)
    (cs : CoxeterSystem M W) (J : Set B) (w : W) :
    Set (G ⧸ T.standardParabolic (eT ⁻¹' J)) :=
  {x | ∃ v : W, cs.BruhatLE v w ∧
    ∃ g : G, (g : G ⧸ T.standardParabolic (eT ⁻¹' J)) = x ∧
      g ∈ T.bruhatCell (eW.symm v) * (T.standardParabolic (eT ⁻¹' J) : Set G)}

theorem bruhatUnionSet_def (T : TauCeti.TitsSystem G) (eT : T.simple ≃ B) (eW : T.WeylGroup ≃* W)
    (cs : CoxeterSystem M W) (J : Set B) (w : W) :
    bruhatUnionSet T eT eW cs J w =
      {x | ∃ v : W, cs.BruhatLE v w ∧
        ∃ g : G, (g : G ⧸ T.standardParabolic (eT ⁻¹' J)) = x ∧
          g ∈ T.bruhatCell (eW.symm v) * (T.standardParabolic (eT ⁻¹' J) : Set G)} := (rfl)

theorem mem_bruhatUnionSet_iff (T : TauCeti.TitsSystem G) (eT : T.simple ≃ B)
    (eW : T.WeylGroup ≃* W) (cs : CoxeterSystem M W) (J : Set B) (w : W)
    (x : G ⧸ T.standardParabolic (eT ⁻¹' J)) :
    x ∈ bruhatUnionSet T eT eW cs J w ↔
      ∃ v : W, cs.BruhatLE v w ∧ x ∈ bruhatCellCoset T eT eW J v := Iff.rfl

theorem eW_symm_simple {T : TauCeti.TitsSystem G} {eT : T.simple ≃ B} {eW : T.WeylGroup ≃* W}
    {cs : CoxeterSystem M W} (hsimple : ∀ s : T.simple, eW s.1 = cs.simple (eT s)) (i : B) :
    eW.symm (cs.simple i) = (eT.symm i).1 := by
  apply eW.injective
  rw [MulEquiv.apply_symm_apply, hsimple, Equiv.apply_symm_apply]

theorem eW_wordProd {T : TauCeti.TitsSystem G} {eT : T.simple ≃ B} {eW : T.WeylGroup ≃* W}
    {cs : CoxeterSystem M W} (hsimple : ∀ s : T.simple, eW s.1 = cs.simple (eT s))
    (l : List T.simple) :
    eW (T.coxeterSystem.wordProd l) = cs.wordProd (l.map eT) := by
  induction l with
  | nil => simp
  | cons s rest ih =>
    rw [CoxeterSystem.wordProd_cons, map_mul, T.coxeterSystem_simple, hsimple, ih,
      List.map_cons, CoxeterSystem.wordProd_cons]

theorem eW_symm_wordProd {T : TauCeti.TitsSystem G} {eT : T.simple ≃ B} {eW : T.WeylGroup ≃* W}
    {cs : CoxeterSystem M W} (hsimple : ∀ s : T.simple, eW s.1 = cs.simple (eT s)) (l : List B) :
    eW.symm (cs.wordProd l) = T.coxeterSystem.wordProd (l.map eT.symm) := by
  apply eW.injective
  rw [MulEquiv.apply_symm_apply, eW_wordProd hsimple, List.map_map]
  have hcomp : (eT ∘ eT.symm) = id := funext eT.apply_symm_apply
  rw [hcomp, List.map_id]

theorem wordLength_eW_symm {T : TauCeti.TitsSystem G} {eT : T.simple ≃ B} {eW : T.WeylGroup ≃* W}
    {cs : CoxeterSystem M W} (hsimple : ∀ s : T.simple, eW s.1 = cs.simple (eT s)) (w : W) :
    T.simpleGenerators.wordLength (eW.symm w) = cs.length w := by
  rw [← T.coxeterSystem_length]
  apply le_antisymm
  · obtain ⟨l, hl, rfl⟩ := cs.exists_isReduced w
    rw [eW_symm_wordProd hsimple, hl.eq]
    exact (T.coxeterSystem.length_wordProd_le _).trans_eq (List.length_map _)
  · obtain ⟨l, hl, hprod⟩ := T.coxeterSystem.exists_isReduced (eW.symm w)
    have hw : cs.wordProd (l.map eT) = w := by
      rw [← eW_wordProd hsimple, ← hprod, MulEquiv.apply_symm_apply]
    calc cs.length w = cs.length (cs.wordProd (l.map eT)) := by rw [hw]
      _ ≤ (l.map eT).length := cs.length_wordProd_le _
      _ = l.length := List.length_map _
      _ = T.coxeterSystem.length (T.coxeterSystem.wordProd l) := hl.eq.symm
      _ = T.coxeterSystem.length (eW.symm w) := by rw [← hprod]

theorem mem_closure_preimage_iff {T : TauCeti.TitsSystem G} {eT : T.simple ≃ B}
    {eW : T.WeylGroup ≃* W} {cs : CoxeterSystem M W}
    (hsimple : ∀ s : T.simple, eW s.1 = cs.simple (eT s)) (J : Set B) (y : T.WeylGroup) :
    y ∈ Subgroup.closure (Subtype.val '' (eT ⁻¹' J)) ↔ eW y ∈ cs.parabolic J := by
  have hsub : (Subgroup.closure (Subtype.val '' (eT ⁻¹' J))).map eW.toMonoidHom =
      cs.parabolic J := by
    rw [MonoidHom.map_closure]
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      change eW s.1 ∈ cs.parabolic J
      rw [hsimple s]
      exact cs.simple_mem_parabolic hs
    · rw [cs.parabolic_le_iff]
      intro i hi
      refine Subgroup.subset_closure ⟨(eT.symm i).1, ⟨eT.symm i, ?_, rfl⟩, ?_⟩
      · simpa using hi
      · change eW (eT.symm i).1 = cs.simple i
        rw [hsimple, Equiv.apply_symm_apply]
  rw [← hsub, Subgroup.mem_map]
  exact ⟨fun hy => ⟨y, hy, rfl⟩, fun ⟨z, hz, hzy⟩ => eW.injective hzy ▸ hz⟩

theorem mem_bruhatCell_mul_parabolic_minimalCosetRep {T : TauCeti.TitsSystem G}
    {eT : T.simple ≃ B} {eW : T.WeylGroup ≃* W} {cs : CoxeterSystem M W}
    (hsimple : ∀ s : T.simple, eW s.1 = cs.simple (eT s)) (J : Set B) (w : W) (g : G) :
    g ∈ T.bruhatCell (eW.symm w) * (T.standardParabolic (eT ⁻¹' J) : Set G) ↔
      g ∈ T.bruhatCell (eW.symm (cs.minimalCosetRep J w)) *
        (T.standardParabolic (eT ⁻¹' J) : Set G) := by
  rw [T.mem_bruhatCell_mul_standardParabolic_iff, T.mem_bruhatCell_mul_standardParabolic_iff]
  have hrel : eW.symm (w⁻¹ * cs.minimalCosetRep J w) ∈
      Subgroup.closure (Subtype.val '' (eT ⁻¹' J)) := by
    rw [mem_closure_preimage_iff hsimple, MulEquiv.apply_symm_apply]
    exact cs.inv_mul_minimalCosetRep_mem J w
  constructor
  · rintro ⟨y, hy, hg⟩
    refine ⟨(eW.symm (w⁻¹ * cs.minimalCosetRep J w))⁻¹ * y, mul_mem (inv_mem hrel) hy, ?_⟩
    convert hg using 2
    rw [← mul_assoc, ← map_inv, ← map_mul, mul_inv_rev, inv_inv]
    simp
  · rintro ⟨y, hy, hg⟩
    refine ⟨eW.symm (w⁻¹ * cs.minimalCosetRep J w) * y, mul_mem hrel hy, ?_⟩
    convert hg using 2
    rw [← mul_assoc, ← map_mul]
    simp

theorem eq_of_mem_bruhatCell_mul_parabolic {T : TauCeti.TitsSystem G} {eT : T.simple ≃ B}
    {eW : T.WeylGroup ≃* W} {cs : CoxeterSystem M W}
    (hsimple : ∀ s : T.simple, eW s.1 = cs.simple (eT s)) {J : Set B} {u₁ u₂ : W}
    (hu₁ : cs.IsMinimalCosetRep J u₁) (hu₂ : cs.IsMinimalCosetRep J u₂) {g₁ g₂ : G}
    (hg₁ : g₁ ∈ T.bruhatCell (eW.symm u₁) * (T.standardParabolic (eT ⁻¹' J) : Set G))
    (hg₂ : g₂ ∈ T.bruhatCell (eW.symm u₂) * (T.standardParabolic (eT ⁻¹' J) : Set G))
    (hcos : (g₁ : G ⧸ T.standardParabolic (eT ⁻¹' J)) =
      (g₂ : G ⧸ T.standardParabolic (eT ⁻¹' J))) :
    u₁ = u₂ := by
  rw [QuotientGroup.eq] at hcos
  have hg₁_u₂ : g₁ ∈ T.bruhatCell (eW.symm u₂) * (T.standardParabolic (eT ⁻¹' J) : Set G) := by
    rcases hg₂ with ⟨a, ha, p, hp, rfl⟩
    refine ⟨a, ha, p * (g₁⁻¹ * (a * p))⁻¹, mul_mem hp (inv_mem hcos), ?_⟩
    group
  obtain ⟨y₁, hy₁, h₁⟩ := (T.mem_bruhatCell_mul_standardParabolic_iff _ _ _).mp hg₁
  obtain ⟨y₂, hy₂, h₂⟩ := (T.mem_bruhatCell_mul_standardParabolic_iff _ _ _).mp hg₁_u₂
  have heq := T.eq_of_mem_bruhatCell_of_mem h₁ h₂
  have heqW : u₁ * eW y₁ = u₂ * eW y₂ := by
    have h := congrArg eW heq
    simpa only [map_mul, MulEquiv.apply_symm_apply] using h
  have hmem : u₁⁻¹ * u₂ ∈ cs.parabolic J := by
    have hmul : u₁⁻¹ * u₂ = eW y₁ * (eW y₂)⁻¹ := by
      calc u₁⁻¹ * u₂ = u₁⁻¹ * (u₂ * eW y₂) * (eW y₂)⁻¹ := by group
        _ = u₁⁻¹ * (u₁ * eW y₁) * (eW y₂)⁻¹ := by rw [← heqW]
        _ = eW y₁ * (eW y₂)⁻¹ := by group
    rw [hmul]
    exact mul_mem ((mem_closure_preimage_iff hsimple J y₁).mp hy₁)
      (inv_mem ((mem_closure_preimage_iff hsimple J y₂).mp hy₂))
  exact hu₁.eq_of_inv_mul_mem cs hu₂ hmem

/-- Disjoint cellular partition of `bruhatUnionSet T eT eW cs J w` into `J`-minimal Bruhat cells.
-/
noncomputable def bruhatUnionSetEquivSigma {T : TauCeti.TitsSystem G} {eT : T.simple ≃ B}
    {eW : T.WeylGroup ≃* W} {cs : CoxeterSystem M W}
    (hsimple : ∀ s : T.simple, eW s.1 = cs.simple (eT s)) (J : Set B) (w : W) :
    bruhatUnionSet T eT eW cs J w ≃
      Σ u : {u : W // cs.IsMinimalCosetRep J u ∧ cs.BruhatLE u (cs.minimalCosetRep J w)},
        bruhatCellCoset T eT eW J u.1 := by
  let I := {u : W // cs.IsMinimalCosetRep J u ∧ cs.BruhatLE u (cs.minimalCosetRep J w)}
  let toUnion : (Σ u : I, bruhatCellCoset T eT eW J u.1) → bruhatUnionSet T eT eW cs J w :=
    fun ⟨u, x⟩ => ⟨x.1, u.1, u.2.2.trans (cs.minimalCosetRep_bruhatLE J w), x.2⟩
  have hbij : Function.Bijective toUnion := by
    constructor
    · rintro ⟨⟨u₁, hu₁, _⟩, ⟨x₁, g₁, rfl, hg₁⟩⟩ ⟨⟨u₂, hu₂, _⟩, ⟨x₂, g₂, rfl, hg₂⟩⟩ h
      have hcos : (g₁ : G ⧸ T.standardParabolic (eT ⁻¹' J)) =
          (g₂ : G ⧸ T.standardParabolic (eT ⁻¹' J)) := congrArg Subtype.val h
      have hu : u₁ = u₂ := eq_of_mem_bruhatCell_mul_parabolic hsimple hu₁ hu₂ hg₁ hg₂ hcos
      subst hu
      congr 1
      exact Subtype.ext hcos
    · rintro ⟨x, v, hv, g, rfl, hg⟩
      let u : I := ⟨cs.minimalCosetRep J v, cs.isMinimalCosetRep_minimalCosetRep J v,
        hv.minimalCosetRep J⟩
      have hgu : g ∈ T.bruhatCell (eW.symm u.1) * (T.standardParabolic (eT ⁻¹' J) : Set G) :=
        (mem_bruhatCell_mul_parabolic_minimalCosetRep hsimple J v g).mp hg
      exact ⟨⟨u, ⟨(g : G ⧸ T.standardParabolic (eT ⁻¹' J)), g, rfl, hgu⟩⟩, rfl⟩
  exact (Equiv.ofBijective toUnion hbij).symm

/-- Every Bruhat lower interval `{u : W // cs.BruhatLE u w}` in a Coxeter group is finite. -/
theorem finite_bruhatLE (cs : CoxeterSystem M W) (w : W) :
    Finite {u : W // cs.BruhatLE u w} := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  have _ : Finite {l : List B // l ∈ ({x | x ∈ ω.sublists} : Set (List B))} :=
    Set.Finite.to_subtype (List.finite_toSet ω.sublists)
  have _ : Finite {l : List B // l.Sublist ω} := by
    refine Finite.of_injective
      (fun l : {l : List B // l.Sublist ω} =>
        (⟨l.1, List.mem_sublists.mpr l.2⟩ :
          {l : List B // l ∈ ({x | x ∈ ω.sublists} : Set (List B))})) ?_
    rintro ⟨l₁, _⟩ ⟨l₂, _⟩ h
    exact Subtype.ext (by simpa using congrArg Subtype.val h)
  let g : {u : W // cs.BruhatLE u (cs.wordProd ω)} → {l : List B // l.Sublist ω} := fun u =>
    let h := (cs.bruhatLE_iff_exists_sublist_wordProd_eq hω).mp u.2
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  refine Finite.of_injective g fun u₁ u₂ h => Subtype.ext ?_
  have h1 := (Classical.choose_spec ((cs.bruhatLE_iff_exists_sublist_wordProd_eq hω).mp u₁.2)).2
  have h2 := (Classical.choose_spec ((cs.bruhatLE_iff_exists_sublist_wordProd_eq hω).mp u₂.2)).2
  have hsub : (g u₁).1 = (g u₂).1 := congrArg Subtype.val h
  exact h1.symm.trans ((congrArg cs.wordProd hsub).trans h2)

/-- Every `J`-minimal Bruhat lower interval is finite. -/
theorem finite_minimalCosetRep_bruhatLE (cs : CoxeterSystem M W) (J : Set B) (w : W) :
    Finite {u : W // cs.IsMinimalCosetRep J u ∧ cs.BruhatLE u (cs.minimalCosetRep J w)} := by
  have _ : Finite {u : W // cs.BruhatLE u (cs.minimalCosetRep J w)} :=
    finite_bruhatLE cs (cs.minimalCosetRep J w)
  refine Finite.of_injective
    (fun u : {u : W // cs.IsMinimalCosetRep J u ∧ cs.BruhatLE u (cs.minimalCosetRep J w)} =>
      (⟨u.1, u.2.2⟩ : {u : W // cs.BruhatLE u (cs.minimalCosetRep J w)})) ?_
  rintro ⟨u₁, _, _⟩ ⟨u₂, _, _⟩ h
  exact Subtype.ext (by simpa using congrArg Subtype.val h)

/-- Combinatorial Bruhat union point-count formula `∑_{u ∈ W^J, u ≤ w^J} q^{ℓ(u)}`. -/
noncomputable def bruhatUnionCard (q : ℕ) (cs : CoxeterSystem M W) (J : Set B) (w : W) : ℕ :=
  let _ : Finite {u : W // cs.IsMinimalCosetRep J u ∧ cs.BruhatLE u (cs.minimalCosetRep J w)} :=
    finite_minimalCosetRep_bruhatLE cs J w
  let _ : Fintype {u : W // cs.IsMinimalCosetRep J u ∧ cs.BruhatLE u (cs.minimalCosetRep J w)} :=
    Fintype.ofFinite _
  ∑ u : {u : W // cs.IsMinimalCosetRep J u ∧ cs.BruhatLE u (cs.minimalCosetRep J w)},
    q ^ cs.length u.1

theorem bruhatUnionCard_eq_sum (q : ℕ) (cs : CoxeterSystem M W) (J : Set B) (w : W)
    [Fintype {u : W // cs.IsMinimalCosetRep J u ∧ cs.BruhatLE u (cs.minimalCosetRep J w)}] :
    bruhatUnionCard q cs J w =
      ∑ u : {u : W // cs.IsMinimalCosetRep J u ∧ cs.BruhatLE u (cs.minimalCosetRep J w)},
        q ^ cs.length u.1 := by
  unfold bruhatUnionCard
  exact Finset.sum_congr (by ext x; simp) fun _ _ => rfl

theorem bruhatUnionCard_minimalCosetRep (q : ℕ) (cs : CoxeterSystem M W) (J : Set B) (w : W) :
    bruhatUnionCard q cs J (cs.minimalCosetRep J w) = bruhatUnionCard q cs J w := by
  let S₁ := {u : W //
    cs.IsMinimalCosetRep J u ∧ cs.BruhatLE u (cs.minimalCosetRep J (cs.minimalCosetRep J w))}
  let S₂ := {u : W // cs.IsMinimalCosetRep J u ∧ cs.BruhatLE u (cs.minimalCosetRep J w)}
  have _ : Finite S₁ := finite_minimalCosetRep_bruhatLE cs J (cs.minimalCosetRep J w)
  have _ : Finite S₂ := finite_minimalCosetRep_bruhatLE cs J w
  let _ : Fintype S₁ := Fintype.ofFinite S₁
  let _ : Fintype S₂ := Fintype.ofFinite S₂
  rw [bruhatUnionCard_eq_sum, bruhatUnionCard_eq_sum]
  refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun u => by
    rw [cs.minimalCosetRep_minimalCosetRep]) _ _ fun u => rfl

theorem bruhatUnionCard_one (q : ℕ) (cs : CoxeterSystem M W) (J : Set B) :
    bruhatUnionCard q cs J 1 = 1 := by
  have hmin1 : cs.minimalCosetRep J 1 = 1 :=
    (cs.isMinimalCosetRep_one J).minimalCosetRep_eq cs
  let S := {u : W // cs.IsMinimalCosetRep J u ∧ cs.BruhatLE u (cs.minimalCosetRep J 1)}
  let u0 : S := ⟨1, cs.isMinimalCosetRep_one J, cs.one_bruhatLE _⟩
  let _ : Unique S :=
    { default := u0
      uniq := fun ⟨u, _, hu⟩ => Subtype.ext (by
        rw [hmin1] at hu
        exact cs.bruhatLE_one_iff.mp hu) }
  rw [bruhatUnionCard_eq_sum, Fintype.sum_unique]
  change q ^ cs.length u0.1 = 1
  simp [u0]

theorem bruhatUnionCard_eq_one_add_of_length_eq_one (q : ℕ) (cs : CoxeterSystem M W) (J : Set B)
    {u : W} (hu : cs.IsMinimalCosetRep J u) (hlen : cs.length u = 1) :
    bruhatUnionCard q cs J u = 1 + q := by
  have hmin : cs.minimalCosetRep J u = u := hu.minimalCosetRep_eq cs
  have hu_ne : u ≠ 1 := fun h => by subst h; simp at hlen
  let S := {v : W // cs.IsMinimalCosetRep J v ∧ cs.BruhatLE v (cs.minimalCosetRep J u)}
  have _ : Finite S := finite_minimalCosetRep_bruhatLE cs J u
  let _ : Fintype S := Fintype.ofFinite S
  let _ : DecidableEq S := Classical.decEq S
  let e1 : S := ⟨1, cs.isMinimalCosetRep_one J, cs.one_bruhatLE _⟩
  let eu : S := ⟨u, hu, by rw [hmin]⟩
  have he_ne : e1 ≠ eu := fun h => hu_ne (congrArg Subtype.val h).symm
  have huniv : (Finset.univ : Finset S) = {e1, eu} := by
    ext ⟨v, hv_min, hv_le⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, e1, eu]
    rw [hmin] at hv_le
    by_cases hvu : v = u
    · exact Or.inr (Subtype.ext hvu)
    · left
      apply Subtype.ext
      change v = 1
      have hlt : cs.length v < cs.length u := hv_le.length_lt_of_ne hvu
      exact cs.length_eq_zero_iff.mp (by omega)
  rw [bruhatUnionCard_eq_sum]
  change ∑ x ∈ (Finset.univ : Finset S), q ^ cs.length x.1 = 1 + q
  rw [huniv, Finset.sum_pair he_ne]
  simp [e1, eu, hlen]

theorem bruhatUnionCard_ge_add_two_of_two_le_length {q : ℕ} (hq : 2 ≤ q) (cs : CoxeterSystem M W)
    (J : Set B) {u : W} (hu : cs.IsMinimalCosetRep J u) (hlen : 2 ≤ cs.length u) :
    q + 2 ≤ bruhatUnionCard q cs J u := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced u
  have hω_eq : cs.length (cs.wordProd ω) = ω.length := hω.eq
  have hω_len : 2 ≤ ω.length := by omega
  have hω_ne : ω ≠ [] := fun h => by simp [h] at hω_len
  let i : B := ω.getLast hω_ne
  let s : W := cs.simple i
  have hmin_u : cs.minimalCosetRep J (cs.wordProd ω) = cs.wordProd ω := hu.minimalCosetRep_eq cs
  have hi_notJ : i ∉ J := by
    intro hiJ
    have hdesc : cs.IsRightDescent (cs.wordProd ω) i := by
      have hsplit : ω = ω.dropLast ++ [i] := (List.dropLast_append_getLast hω_ne).symm
      rw [cs.isRightDescent_iff]
      have hprod : cs.wordProd ω * cs.simple i = cs.wordProd ω.dropLast := by
        conv_lhs => rw [hsplit]
        rw [cs.wordProd_append, cs.wordProd_singleton, mul_assoc, cs.simple_mul_simple_self,
          mul_one]
      have hle : cs.length (cs.wordProd ω * cs.simple i) ≤ ω.length - 1 := by
        rw [hprod]
        simpa [List.length_dropLast] using cs.length_wordProd_le ω.dropLast
      rcases cs.length_mul_simple (cs.wordProd ω) i with h | h <;> omega
    exact cs.isMinimalCosetRep_iff.mp hu i hiJ hdesc
  have hs_min : cs.IsMinimalCosetRep J s := by
    rw [cs.isMinimalCosetRep_iff]
    intro j hj
    rw [cs.isRightDescent_iff]
    have hne : j ≠ i := fun h => hi_notJ (h ▸ hj)
    have h2 : cs.length (cs.simple i * cs.simple j) = 2 := by
      rcases cs.length_simple_mul (cs.simple j) i with h | h
      · rw [cs.length_simple] at h; exact h
      · rw [cs.length_simple] at h
        have h0 : cs.length (cs.simple i * cs.simple j) = 0 := by omega
        have heq := cs.length_eq_zero_iff.mp h0
        have hsi : cs.simple i = cs.simple j := by
          calc cs.simple i = cs.simple i * cs.simple j * cs.simple j := by
                rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
            _ = cs.simple j := by rw [heq, one_mul]
        exact absurd (cs.simple_injective hsi).symm hne
    change ¬ cs.length (cs.simple i * cs.simple j) + 1 = cs.length (cs.simple i)
    rw [cs.length_simple, h2]
    omega
  have hs_le : cs.BruhatLE s (cs.wordProd ω) := by
    rw [cs.bruhatLE_iff_exists_sublist_wordProd_eq hω]
    refine ⟨[i], ?_, cs.wordProd_singleton i⟩
    have hsplit : ω = ω.dropLast ++ [i] := (List.dropLast_append_getLast hω_ne).symm
    conv_rhs => rw [hsplit]
    exact List.sublist_append_right _ _
  let S := {v : W //
    cs.IsMinimalCosetRep J v ∧ cs.BruhatLE v (cs.minimalCosetRep J (cs.wordProd ω))}
  have _ : Finite S := finite_minimalCosetRep_bruhatLE cs J (cs.wordProd ω)
  let _ : Fintype S := Fintype.ofFinite S
  let _ : DecidableEq S := Classical.decEq S
  let e1 : S := ⟨1, cs.isMinimalCosetRep_one J, cs.one_bruhatLE _⟩
  let es : S := ⟨s, hs_min, by rw [hmin_u]; exact hs_le⟩
  let eu : S := ⟨cs.wordProd ω, hu, by rw [hmin_u]⟩
  have h1s : e1 ≠ es := fun h => by
    have := congrArg (fun x : S => cs.length x.1) h
    simp [e1, es, s] at this
  have h1u : e1 ≠ eu := fun h => by
    have := congrArg (fun x : S => cs.length x.1) h
    simp [e1, eu] at this
    omega
  have hsu : es ≠ eu := fun h => by
    have := congrArg (fun x : S => cs.length x.1) h
    simp [es, eu, s] at this
    omega
  have hsub : ({e1, es, eu} : Finset S) ⊆ Finset.univ := Finset.subset_univ _
  have hsum_le : (∑ x ∈ ({e1, es, eu} : Finset S), q ^ cs.length x.1) ≤
      bruhatUnionCard q cs J (cs.wordProd ω) := by
    rw [bruhatUnionCard_eq_sum]
    exact Finset.sum_le_sum_of_subset hsub
  have h3 : ∑ x ∈ ({e1, es, eu} : Finset S), q ^ cs.length x.1 =
      1 + q + q ^ cs.length (cs.wordProd ω) := by
    rw [Finset.sum_insert (by simp [h1s, h1u]), Finset.sum_pair hsu]
    simp [e1, es, eu, s, add_assoc]
  have hqpow : 1 ≤ q ^ cs.length (cs.wordProd ω) := Nat.one_le_pow _ _ (by omega)
  omega

theorem bruhatUnionCard_strictMono {q : ℕ} (hq : 1 ≤ q) (cs : CoxeterSystem M W) (J : Set B)
    {u₁ u₂ : W} (hu₁ : cs.IsMinimalCosetRep J u₁) (hu₂ : cs.IsMinimalCosetRep J u₂)
    (hle : cs.BruhatLE u₁ u₂) (hne : u₁ ≠ u₂) :
    bruhatUnionCard q cs J u₁ < bruhatUnionCard q cs J u₂ := by
  let S₁ := {v : W // cs.IsMinimalCosetRep J v ∧ cs.BruhatLE v (cs.minimalCosetRep J u₁)}
  let S₂ := {v : W // cs.IsMinimalCosetRep J v ∧ cs.BruhatLE v (cs.minimalCosetRep J u₂)}
  have _ : Finite S₁ := finite_minimalCosetRep_bruhatLE cs J u₁
  have _ : Finite S₂ := finite_minimalCosetRep_bruhatLE cs J u₂
  let _ : Fintype S₁ := Fintype.ofFinite S₁
  let _ : Fintype S₂ := Fintype.ofFinite S₂
  let _ : DecidableEq S₂ := Classical.decEq S₂
  have hmin₁ : cs.minimalCosetRep J u₁ = u₁ := hu₁.minimalCosetRep_eq cs
  have hmin₂ : cs.minimalCosetRep J u₂ = u₂ := hu₂.minimalCosetRep_eq cs
  let f : S₁ → S₂ := fun ⟨v, hv_min, hv_le⟩ =>
    ⟨v, hv_min, by rw [hmin₂]; rw [hmin₁] at hv_le; exact hv_le.trans hle⟩
  let emb : S₁ ↪ S₂ :=
    ⟨f, fun ⟨v₁, _, _⟩ ⟨v₂, _, _⟩ h => Subtype.ext (show v₁ = v₂ from congrArg Subtype.val h)⟩
  let eu₂ : S₂ := ⟨u₂, hu₂, by rw [hmin₂]⟩
  have hnotmem : eu₂ ∉ Finset.univ.map emb := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    rintro ⟨v, _, hv⟩ h
    have hv_eq : v = u₂ := congrArg Subtype.val h
    rw [hv_eq, hmin₁] at hv
    exact hne (hle.antisymm hv)
  have hsub : insert eu₂ (Finset.univ.map emb) ⊆ Finset.univ := Finset.subset_univ _
  have hsum_le : (∑ x ∈ insert eu₂ (Finset.univ.map emb), q ^ cs.length x.1) ≤
      bruhatUnionCard q cs J u₂ := by
    rw [bruhatUnionCard_eq_sum]
    exact Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert hnotmem, Finset.sum_map] at hsum_le
  have h1eq : (∑ x : S₁, q ^ cs.length (emb x).1) = bruhatUnionCard q cs J u₁ := by
    rw [bruhatUnionCard_eq_sum]
    rfl
  have hpos : 0 < q ^ cs.length eu₂.1 := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
  omega

/-- Canonical minimal-length representative of a `(W_I, W_J)`-double coset in a Coxeter group,
depending only on the double coset `DoubleCoset.mk (cs.parabolic I) (cs.parabolic J) w`. -/
noncomputable def minDoubleCosetRepOfCoset (cs : CoxeterSystem M W) (I J : Set B)
    (c : DoubleCoset.Quotient (cs.parabolic I : Set W) (cs.parabolic J : Set W)) : W :=
  let S : Set ℕ := (fun x : W => cs.length x) ''
    {x : W | DoubleCoset.mk (cs.parabolic I) (cs.parabolic J) x = c}
  have hne : S.Nonempty := by
    obtain ⟨w, rfl⟩ := Quotient.exists_rep c
    exact ⟨cs.length w, w, rfl, rfl⟩
  Classical.choose (Nat.sInf_mem hne)

private theorem minDoubleCosetRepOfCoset_spec (cs : CoxeterSystem M W) (I J : Set B)
    (c : DoubleCoset.Quotient (cs.parabolic I : Set W) (cs.parabolic J : Set W)) :
    DoubleCoset.mk (cs.parabolic I) (cs.parabolic J) (minDoubleCosetRepOfCoset cs I J c) = c ∧
      ∀ x : W, DoubleCoset.mk (cs.parabolic I) (cs.parabolic J) x = c →
        cs.length (minDoubleCosetRepOfCoset cs I J c) ≤ cs.length x := by
  let S : Set ℕ :=
    cs.length '' {x : W | DoubleCoset.mk (cs.parabolic I) (cs.parabolic J) x = c}
  have hne : S.Nonempty := by
    obtain ⟨w, rfl⟩ := Quotient.exists_rep c
    exact ⟨cs.length w, w, rfl, rfl⟩
  have hspec := Classical.choose_spec (Nat.sInf_mem hne)
  refine ⟨hspec.1, fun x hx => ?_⟩
  change cs.length (Classical.choose (Nat.sInf_mem hne)) ≤ cs.length x
  rw [hspec.2]
  exact Nat.sInf_le ⟨x, hx, rfl⟩

/-- Canonical minimal-length representative of `w` in its `(W_I, W_J)`-double coset. -/
noncomputable def minDoubleCosetRep (cs : CoxeterSystem M W) (I J : Set B) (w : W) : W :=
  minDoubleCosetRepOfCoset cs I J (DoubleCoset.mk (cs.parabolic I) (cs.parabolic J) w)

theorem minDoubleCosetRep_eq_of_mem_doubleCoset (cs : CoxeterSystem M W) (I J : Set B)
    {w₁ w₂ : W} (h : w₂ ∈ DoubleCoset.doubleCoset w₁ (cs.parabolic I) (cs.parabolic J)) :
    minDoubleCosetRep cs I J w₁ = minDoubleCosetRep cs I J w₂ := by
  unfold minDoubleCosetRep
  congr 1
  exact DoubleCoset.eq.mpr (DoubleCoset.mem_doubleCoset.mp h)

theorem minDoubleCosetRep_mem_doubleCoset (cs : CoxeterSystem M W) (I J : Set B) (w : W) :
    minDoubleCosetRep cs I J w ∈ DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J) := by
  have h := (minDoubleCosetRepOfCoset_spec cs I J
    (DoubleCoset.mk (cs.parabolic I) (cs.parabolic J) w)).1
  exact DoubleCoset.mem_doubleCoset.mpr (DoubleCoset.eq.mp h.symm)

theorem length_minDoubleCosetRep_le (cs : CoxeterSystem M W) (I J : Set B) {w x : W}
    (hx : x ∈ DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J)) :
    cs.length (minDoubleCosetRep cs I J w) ≤ cs.length x := by
  have h := (minDoubleCosetRepOfCoset_spec cs I J
    (DoubleCoset.mk (cs.parabolic I) (cs.parabolic J) w)).2 x
  exact h (DoubleCoset.eq.mpr (DoubleCoset.mem_doubleCoset.mp hx)).symm

theorem isMinimalCosetRep_minDoubleCosetRep (cs : CoxeterSystem M W) (I J : Set B) (w : W) :
    cs.IsMinimalCosetRep J (minDoubleCosetRep cs I J w) := by
  rw [cs.isMinimalCosetRep_iff]
  intro j hj hdesc
  have hmem := minDoubleCosetRep_mem_doubleCoset cs I J w
  rw [DoubleCoset.mem_doubleCoset] at hmem
  obtain ⟨a, ha, b, hb, hab⟩ := hmem
  have hmem' : minDoubleCosetRep cs I J w * cs.simple j ∈
      DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J) := by
    rw [DoubleCoset.mem_doubleCoset]
    refine ⟨a, ha, b * cs.simple j, mul_mem hb (cs.simple_mem_parabolic hj), ?_⟩
    rw [hab, mul_assoc]
  have hle := length_minDoubleCosetRep_le cs I J hmem'
  have hlt := cs.isRightDescent_iff.mp hdesc
  omega

@[simp]
theorem minDoubleCosetRep_empty (cs : CoxeterSystem M W) (J : Set B) (w : W) :
    minDoubleCosetRep cs ∅ J w = cs.minimalCosetRep J w := by
  rw [cs.eq_minimalCosetRep_iff]
  refine ⟨isMinimalCosetRep_minDoubleCosetRep cs ∅ J w, ?_⟩
  have hmem := minDoubleCosetRep_mem_doubleCoset cs ∅ J w
  rw [cs.parabolic_empty, DoubleCoset.mem_doubleCoset] at hmem
  obtain ⟨a, ha, b, hb, hab⟩ := hmem
  rw [SetLike.mem_coe, Subgroup.mem_bot] at ha
  subst ha
  rw [one_mul] at hab
  rw [hab, inv_mul_cancel_left]
  exact hb

@[simp]
theorem minDoubleCosetRep_one (cs : CoxeterSystem M W) (I J : Set B) :
    minDoubleCosetRep cs I J 1 = 1 := by
  have hmem1 : (1 : W) ∈ DoubleCoset.doubleCoset (1 : W) (cs.parabolic I) (cs.parabolic J) :=
    DoubleCoset.mem_doubleCoset.mpr
      ⟨1, SetLike.mem_coe.mpr (one_mem _), 1, SetLike.mem_coe.mpr (one_mem _), by simp⟩
  have hle := length_minDoubleCosetRep_le cs I J hmem1
  rw [cs.length_one] at hle
  exact cs.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle)

end GeneralTitsBruhat

/-! ### 2. Affine Bruhat Cell Bijection and Cardinality Theorems -/

section AffineBruhatBijection

variable {t : DynkinType} {ht : t.Valid}

/-- The Bruhat union in `kottwitzKernel D k ⧸ P_J` for the affine Bruhat–Tits Tits system. -/
noncomputable abbrev affineBruhatUnion (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice))
    (J : Set (Option (Fin t.rank))) (w : (affineCoxeterMatrix t ht).Group) :
    Set (kottwitzKernel D k ⧸
      (affineTitsSystem D k htame).standardParabolic
        ((affineTitsSimpleEquiv D k htame) ⁻¹' J)) :=
  bruhatUnionSet (affineTitsSystem D k htame) (affineTitsSimpleEquiv D k htame)
    (affineTitsWeylMulEquiv D k htame) (affineCoxeterMatrix t ht).toCoxeterSystem J w

private lemma affineSimpleRootElem_inv_mul (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (s : Option (Fin t.rank)) (c₁ c₂ : k) :
    (affineSimpleRootElem D k s c₂)⁻¹ * affineSimpleRootElem D k s c₁ =
      affineSimpleRootElem D k s (c₁ - c₂) := by
  rw [affineSimpleRootElem_def, affineSimpleRootElem_def, affineSimpleRootElem_def,
    ← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add]
  congr 2
  ext n
  by_cases hn : n = affineSimpleShift s
  · subst hn; simp [sub_eq_add_neg, add_comm]
  · simp [hn]

private def leftMulCoset {G : Type*} [Group G] (P : Subgroup G) (g : G) :
    G ⧸ P → G ⧸ P :=
  Quotient.lift (fun h : G => ((g * h : G) : G ⧸ P)) fun h₁ h₂ hrel => by
    have hrel' : h₁⁻¹ * h₂ ∈ P := QuotientGroup.eq.mp (Quotient.sound hrel)
    rw [QuotientGroup.eq]
    have hmul : (g * h₁)⁻¹ * (g * h₂) = h₁⁻¹ * h₂ := by
      rw [mul_inv_rev, mul_assoc, ← mul_assoc g⁻¹ g, inv_mul_cancel, one_mul]
    rwa [hmul]

private theorem leftMulCoset_coe {G : Type*} [Group G] (P : Subgroup G) (g h : G) :
    leftMulCoset P g (h : G ⧸ P) = ((g * h : G) : G ⧸ P) := rfl

private theorem titsStep_bruhatCell_mul {G B W : Type*} [Group G] [Group W]
    {M : CoxeterMatrix B} {T : TauCeti.TitsSystem G} {eT : T.simple ≃ B}
    {eW : T.WeylGroup ≃* W} {cs : CoxeterSystem M W}
    (hsimple : ∀ s : T.simple, eW s.1 = cs.simple (eT s))
    (i : B) {u' : W} (hdesc : cs.IsLeftDescent u' i) :
    T.bruhatCell (eW.symm (cs.simple i)) * T.bruhatCell (eW.symm (cs.simple i * u')) =
      T.bruhatCell (eW.symm u') := by
  have hv_len := cs.isLeftDescent_iff.mp hdesc
  have hsi_mem : eW.symm (cs.simple i) ∈ T.simple := by
    rw [eW_symm_simple hsimple]; exact (eT.symm i).2
  have hmul_eq : eW.symm (cs.simple i) * eW.symm (cs.simple i * u') = eW.symm u' := by
    rw [← map_mul, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
  rw [← hmul_eq]
  refine T.bruhatCell_mul_eq_of_wordLength_le hsi_mem ?_
  rw [hmul_eq, wordLength_eW_symm hsimple, wordLength_eW_symm hsimple]
  omega

private noncomputable def titsBruhatCellCosetStepEquiv
    {k : Type*} [Field k] {G B W : Type*} [Group G] [Group W]
    {M : CoxeterMatrix B} (T : TauCeti.TitsSystem G) (eT : T.simple ≃ B)
    (eW : T.WeylGroup ≃* W) (cs : CoxeterSystem M W)
    (hsimple : ∀ s : T.simple, eW s.1 = cs.simple (eT s))
    (J : Set B) (i : B) {u' : W}
    (hu : cs.IsMinimalCosetRep J u') (hdesc : cs.IsLeftDescent u' i)
    (ri : G) (xi : k → G)
    (hri_cell : ri ∈ T.bruhatCell (eW.symm (cs.simple i)))
    (hxi_B : ∀ c, xi c ∈ T.subgroupB)
    (hxi_diff : ∀ c₁ c₂, (xi c₂)⁻¹ * xi c₁ = xi (c₁ - c₂))
    (hconj : ∀ c, c ≠ 0 → ri⁻¹ * xi c * ri ∈ T.bruhatCell (eW.symm (cs.simple i)))
    (hfactor : ∀ b ∈ T.subgroupB, ∃ c : k, ∃ b' ∈ T.subgroupB,
      ri⁻¹ * b' * ri ∈ T.subgroupB ∧ b = xi c * b') :
    k × bruhatCellCoset T eT eW J (cs.simple i * u') ≃ bruhatCellCoset T eT eW J u' := by
  let P := T.standardParabolic (eT ⁻¹' J)
  let v := cs.simple i * u'
  have hv_min : cs.IsMinimalCosetRep J v := hu.simple_mul_of_isLeftDescent cs hdesc
  have hv_len : cs.length v + 1 = cs.length u' := cs.isLeftDescent_iff.mp hdesc
  have hcell_mul := titsStep_bruhatCell_mul hsimple i hdesc
  have hmem : ∀ (c : k) {h : G}, h ∈ T.bruhatCell (eW.symm v) * (P : Set G) →
      xi c * ri * h ∈ T.bruhatCell (eW.symm u') * (P : Set G) := fun c h hh => by
    have hxr : xi c * ri ∈ T.bruhatCell (eW.symm (cs.simple i)) := by
      rw [T.bruhatCell_eq_doubleCoset hri_cell, DoubleCoset.mem_doubleCoset]
      exact ⟨xi c, hxi_B c, 1, one_mem _, (mul_one _).symm⟩
    rcases hh with ⟨h₀, hh₀, p, hp, rfl⟩
    exact ⟨xi c * ri * h₀, hcell_mul ▸ Set.mul_mem_mul hxr hh₀, p, hp, mul_assoc _ _ _⟩
  let φ : k × bruhatCellCoset T eT eW J v → bruhatCellCoset T eT eW J u' := fun ⟨c, y⟩ =>
    ⟨leftMulCoset P (xi c * ri) y.1, by
      obtain ⟨h, hh_eq, hh⟩ := y.2
      exact ⟨xi c * ri * h, by rw [← hh_eq, leftMulCoset_coe], hmem c hh⟩⟩
  refine Equiv.ofBijective φ ⟨?_, ?_⟩
  · rintro ⟨c₁, ⟨y₁, h₁, rfl, hh₁⟩⟩ ⟨c₂, ⟨y₂, h₂, rfl, hh₂⟩⟩ heq
    have hcos : (xi c₁ * ri * h₁)⁻¹ * (xi c₂ * ri * h₂) ∈ P :=
      QuotientGroup.eq.mp (congrArg Subtype.val heq)
    have hc_eq : c₁ = c₂ := by
      by_contra hne
      have hconj_cell := hconj (c₁ - c₂) (sub_ne_zero.mpr hne)
      have hconj_eq : ri⁻¹ * xi (c₁ - c₂) * ri * h₁ =
          h₂ * ((xi c₁ * ri * h₁)⁻¹ * (xi c₂ * ri * h₂))⁻¹ := by
        rw [← hxi_diff c₁ c₂, mul_inv_rev, inv_inv, mul_inv_rev, mul_inv_rev]
        simp only [mul_assoc, mul_inv_cancel_left]
      have hlhs : ri⁻¹ * xi (c₁ - c₂) * ri * h₁ ∈ T.bruhatCell (eW.symm u') * (P : Set G) := by
        rcases hh₁ with ⟨h₀, hh₀, p, hp, rfl⟩
        exact ⟨ri⁻¹ * xi (c₁ - c₂) * ri * h₀,
          hcell_mul ▸ Set.mul_mem_mul hconj_cell hh₀, p, hp, mul_assoc _ _ _⟩
      have hrhs : ri⁻¹ * xi (c₁ - c₂) * ri * h₁ ∈ T.bruhatCell (eW.symm v) * (P : Set G) := by
        rw [hconj_eq]
        rcases hh₂ with ⟨h₀, hh₀, p, hp, rfl⟩
        exact ⟨h₀, hh₀, p * ((xi c₁ * ri * h₁)⁻¹ * (xi c₂ * ri * (h₀ * p)))⁻¹,
          P.mul_mem hp (P.inv_mem hcos), (mul_assoc _ _ _).symm⟩
      have huv := eq_of_mem_bruhatCell_mul_parabolic hsimple hu hv_min hlhs hrhs rfl
      have hlen_eq := congrArg cs.length huv
      omega
    subst hc_eq
    congr 1
    apply Subtype.ext
    rw [QuotientGroup.eq]
    have hcancel : (xi c₁ * ri * h₁)⁻¹ * (xi c₁ * ri * h₂) = h₁⁻¹ * h₂ := by
      rw [mul_inv_rev, mul_assoc, ← mul_assoc (xi c₁ * ri)⁻¹, inv_mul_cancel, one_mul]
    rwa [← hcancel]
  · rintro ⟨x, g, rfl, g₀, hg₀, p, hp, rfl⟩
    rw [← hcell_mul] at hg₀
    rcases hg₀ with ⟨a, ha, h₀, hh₀, rfl⟩
    rw [T.bruhatCell_eq_doubleCoset hri_cell, DoubleCoset.mem_doubleCoset] at ha
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := ha
    obtain ⟨c, b₁', hb₁', hconj_B, hb₁_eq⟩ := hfactor b₁ hb₁
    have hbh₀ : ri⁻¹ * b₁' * ri * b₂ * h₀ ∈ T.bruhatCell (eW.symm v) := by
      rw [T.bruhatCell_eq_doubleCoset hh₀, DoubleCoset.mem_doubleCoset]
      exact ⟨ri⁻¹ * b₁' * ri * b₂, T.subgroupB.mul_mem hconj_B hb₂, 1, one_mem _, (mul_one _).symm⟩
    let h : G := ri⁻¹ * b₁' * ri * b₂ * h₀ * p
    have hh_mem : h ∈ T.bruhatCell (eW.symm v) * (P : Set G) :=
      ⟨ri⁻¹ * b₁' * ri * b₂ * h₀, hbh₀, p, hp, rfl⟩
    refine ⟨⟨c, ⟨(h : G ⧸ P), h, rfl, hh_mem⟩⟩, Subtype.ext ?_⟩
    change ((xi c * ri * h : G) : G ⧸ P) = _
    congr 1
    dsimp only [h]
    rw [hb₁_eq]
    simp only [mul_assoc, mul_inv_cancel_left]

private noncomputable def affineBruhatCellCosetStepEquiv (D : t.ChevalleyDatum ht) (k : Type v)
    [Field k] (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice))
    (J : Set (Option (Fin t.rank))) (i : Option (Fin t.rank))
    {u' : (affineCoxeterMatrix t ht).Group}
    (hu : (affineCoxeterMatrix t ht).toCoxeterSystem.IsMinimalCosetRep J u')
    (hdesc : (affineCoxeterMatrix t ht).toCoxeterSystem.IsLeftDescent u' i) :
    k × bruhatCellCoset (affineTitsSystem D k htame) (affineTitsSimpleEquiv D k htame)
        (affineTitsWeylMulEquiv D k htame) J
        ((affineCoxeterMatrix t ht).toCoxeterSystem.simple i * u') ≃
      bruhatCellCoset (affineTitsSystem D k htame) (affineTitsSimpleEquiv D k htame)
        (affineTitsWeylMulEquiv D k htame) J u' :=
  let ri : kottwitzKernel D k :=
    ⟨(prAffSimpleRep D k i).1, affineWeylAmb_le_kottwitzKernel D k (prAffSimpleRep D k i).2⟩
  let xi : k → kottwitzKernel D k := fun c =>
    ⟨affineSimpleRootElem D k i c,
      iwahoriAmb_le_kottwitzKernel D k htame (affineSimpleRootElem_mem_iwahoriAmb D k i c)⟩
  titsBruhatCellCosetStepEquiv (affineTitsSystem D k htame) (affineTitsSimpleEquiv D k htame)
    (affineTitsWeylMulEquiv D k htame) (affineCoxeterMatrix t ht).toCoxeterSystem
    (affineTitsWeylMulEquiv_simple D k htame) J i hu hdesc ri xi
    (affineSimpleRep_mem_affineTitsSystem_bruhatCell D k htame i)
    (fun c => by
      rw [affineTitsSystem_subgroupB]
      exact Subgroup.mem_subgroupOf.mpr (affineSimpleRootElem_mem_iwahoriAmb D k i c))
    (fun c₁ c₂ => Subtype.ext (affineSimpleRootElem_inv_mul D k i c₁ c₂))
    (fun c hc => by
      have hri_cell := affineSimpleRep_mem_affineTitsSystem_bruhatCell D k htame i
      have hconj_amb := affineSimpleRep_inv_mul_rootElem_mul_mem D k htame i hc
      rw [DoubleCoset.mem_doubleCoset] at hconj_amb
      obtain ⟨b₁, hb₁, b₂, hb₂, hb_eq⟩ := hconj_amb
      rw [(affineTitsSystem D k htame).bruhatCell_eq_doubleCoset hri_cell,
        DoubleCoset.mem_doubleCoset]
      refine ⟨⟨b₁, iwahoriAmb_le_kottwitzKernel D k htame hb₁⟩, ?_,
        ⟨b₂, iwahoriAmb_le_kottwitzKernel D k htame hb₂⟩, ?_, Subtype.ext hb_eq⟩
      · rw [affineTitsSystem_subgroupB]; exact Subgroup.mem_subgroupOf.mpr hb₁
      · rw [affineTitsSystem_subgroupB]; exact Subgroup.mem_subgroupOf.mpr hb₂)
    (fun b hb => by
      rw [affineTitsSystem_subgroupB] at hb
      obtain ⟨c, b', hb', hconj', hbeq⟩ :=
        iwahoriAmb_factor_left_coeff D k htame i (Subgroup.mem_subgroupOf.mp hb)
      refine ⟨c, ⟨b', iwahoriAmb_le_kottwitzKernel D k htame hb'⟩, ?_, ?_, Subtype.ext hbeq⟩
      · rw [affineTitsSystem_subgroupB]; exact Subgroup.mem_subgroupOf.mpr hb'
      · rw [affineTitsSystem_subgroupB]; exact Subgroup.mem_subgroupOf.mpr hconj')

/-- **Affine Bruhat cell bijection**: for every `J`-minimal coset representative `u`, the
`u`-Bruhat cell in `kottwitzKernel D k ⧸ P_J` is in explicit bijection with
`Fin (cs.length u) → k`. -/
noncomputable def affineBruhatCellCosetEquiv (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice))
    (J : Set (Option (Fin t.rank))) (u : (affineCoxeterMatrix t ht).Group)
    (hu : (affineCoxeterMatrix t ht).toCoxeterSystem.IsMinimalCosetRep J u) :
    bruhatCellCoset (affineTitsSystem D k htame) (affineTitsSimpleEquiv D k htame)
      (affineTitsWeylMulEquiv D k htame) J u ≃
      (Fin ((affineCoxeterMatrix t ht).toCoxeterSystem.length u) → k) := by
  let T := affineTitsSystem D k htame
  let eT := affineTitsSimpleEquiv D k htame
  let eW := affineTitsWeylMulEquiv D k htame
  let cs := (affineCoxeterMatrix t ht).toCoxeterSystem
  let P := T.standardParabolic (eT ⁻¹' J)
  suffices H : ∀ n : ℕ, ∀ u : (affineCoxeterMatrix t ht).Group, cs.IsMinimalCosetRep J u →
      cs.length u = n → Nonempty (bruhatCellCoset T eT eW J u ≃ (Fin n → k)) from
    Classical.choice (H (cs.length u) u hu rfl)
  intro n
  induction n with
  | zero =>
    intro u _ hlen
    have hu1 : u = 1 := cs.length_eq_zero_iff.mp hlen
    subst hu1
    let x0 : bruhatCellCoset T eT eW J 1 :=
      ⟨((1 : kottwitzKernel D k) : kottwitzKernel D k ⧸ P), 1, rfl,
        ⟨1, by rw [map_one, T.bruhatCell_one]; exact one_mem _, 1, one_mem _, mul_one 1⟩⟩
    have huniq : ∀ y : bruhatCellCoset T eT eW J 1, y = x0 := by
      rintro ⟨x, g, rfl, b, hb, p, hp, rfl⟩
      apply Subtype.ext
      rw [map_one, T.bruhatCell_one] at hb
      change ((b * p : kottwitzKernel D k) : kottwitzKernel D k ⧸ P) =
        ((1 : kottwitzKernel D k) : kottwitzKernel D k ⧸ P)
      rw [QuotientGroup.eq]
      simpa using P.inv_mem (P.mul_mem (T.subgroupB_le_standardParabolic _ hb) hp)
    refine ⟨{ toFun := fun _ i => Fin.elim0 i
              invFun := fun _ => x0
              left_inv := fun y => (huniq y).symm
              right_inv := fun f => funext fun i => Fin.elim0 i }⟩
  | succ n ih =>
    intro u hu hlen
    obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced u
    have hω_len : ω.length = n + 1 := by rwa [← hω.eq]
    cases ω with
    | nil => simp at hω_len
    | cons i rest =>
      let u' := cs.wordProd (i :: rest)
      let v := cs.simple i * u'
      have hlen_u' : cs.length u' = n + 1 := hlen
      have hv_eq : v = cs.wordProd rest := by
        simp [v, u', cs.wordProd_cons, ← mul_assoc]
      have hdesc : cs.IsLeftDescent u' i := by
        rw [cs.isLeftDescent_iff]
        have h1 : cs.length (cs.simple i * u') ≤ rest.length := by
          change cs.length v ≤ rest.length
          rw [hv_eq]; exact cs.length_wordProd_le rest
        simp only [List.length_cons] at hω_len
        rcases cs.length_simple_mul u' i with h | h <;> omega
      have hv_min : cs.IsMinimalCosetRep J v := hu.simple_mul_of_isLeftDescent cs hdesc
      have hv_len : cs.length v = n := by
        have h1 := cs.isLeftDescent_iff.mp hdesc
        change cs.length v + 1 = cs.length u' at h1
        omega
      obtain ⟨eIH⟩ := ih v hv_min hv_len
      let eStep : bruhatCellCoset T eT eW J u' ≃ k × (Fin n → k) :=
        (affineBruhatCellCosetStepEquiv D k htame J i hu hdesc).symm.trans
          ((Equiv.refl k).prodCongr eIH)
      exact ⟨eStep.trans (Fin.consEquiv fun _ => k)⟩

/-- Full cellular bijection of `affineBruhatUnion D k htame J w` with the disjoint union of affine
spaces `Fin (cs.length u) → k` over `J`-minimal `u ≤ w^J`. -/
noncomputable def affineBruhatUnionEquivSigma (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice))
    (J : Set (Option (Fin t.rank))) (w : (affineCoxeterMatrix t ht).Group) :
    affineBruhatUnion D k htame J w ≃
      Σ u : {u : (affineCoxeterMatrix t ht).Group //
          (affineCoxeterMatrix t ht).toCoxeterSystem.IsMinimalCosetRep J u ∧
          (affineCoxeterMatrix t ht).toCoxeterSystem.BruhatLE u
            ((affineCoxeterMatrix t ht).toCoxeterSystem.minimalCosetRep J w)},
        (Fin ((affineCoxeterMatrix t ht).toCoxeterSystem.length u.1) → k) :=
  (bruhatUnionSetEquivSigma (affineTitsWeylMulEquiv_simple D k htame) J w).trans
    (Equiv.sigmaCongrRight fun u => affineBruhatCellCosetEquiv D k htame J u.1 u.2.1)

/-- For a finite field `k`, the affine Bruhat union is finite with cardinality
`bruhatUnionCard (Nat.card k) cs J w`. -/
theorem finite_affineBruhatUnion (D : t.ChevalleyDatum ht) (k : Type v) [Field k] [Finite k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice))
    (J : Set (Option (Fin t.rank))) (w : (affineCoxeterMatrix t ht).Group) :
    Finite (affineBruhatUnion D k htame J w) := by
  have _ := finite_minimalCosetRep_bruhatLE (affineCoxeterMatrix t ht).toCoxeterSystem J w
  exact Equiv.finite_iff (affineBruhatUnionEquivSigma D k htame J w) |>.mpr inferInstance

theorem card_affineBruhatUnion (D : t.ChevalleyDatum ht) (k : Type v) [Field k] [Finite k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice))
    (J : Set (Option (Fin t.rank))) (w : (affineCoxeterMatrix t ht).Group) :
    Nat.card (affineBruhatUnion D k htame J w) =
      bruhatUnionCard (Nat.card k) (affineCoxeterMatrix t ht).toCoxeterSystem J w := by
  let cs := (affineCoxeterMatrix t ht).toCoxeterSystem
  have _ := finite_minimalCosetRep_bruhatLE cs J w
  let _ : Fintype {u : (affineCoxeterMatrix t ht).Group //
      cs.IsMinimalCosetRep J u ∧ cs.BruhatLE u (cs.minimalCosetRep J w)} := Fintype.ofFinite _
  let _ : Fintype k := Fintype.ofFinite k
  rw [Nat.card_congr (affineBruhatUnionEquivSigma D k htame J w), Nat.card_eq_fintype_card,
    Fintype.card_sigma, bruhatUnionCard_eq_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card]

/-- For an infinite field `k` and positive-length `J`-minimal representative, the affine Bruhat
union has the same cardinality as `k`. -/
theorem nonempty_equiv_affineBruhatUnion_of_infinite (D : t.ChevalleyDatum ht) (k : Type v)
    [Field k] [Infinite k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice))
    (J : Set (Option (Fin t.rank))) (w : (affineCoxeterMatrix t ht).Group)
    (hpos : 1 ≤ (affineCoxeterMatrix t ht).toCoxeterSystem.length
      ((affineCoxeterMatrix t ht).toCoxeterSystem.minimalCosetRep J w)) :
    Nonempty (affineBruhatUnion D k htame J w ≃ k) := by
  let cs := (affineCoxeterMatrix t ht).toCoxeterSystem
  let I := {u : (affineCoxeterMatrix t ht).Group //
    cs.IsMinimalCosetRep J u ∧ cs.BruhatLE u (cs.minimalCosetRep J w)}
  have _ : Finite I := finite_minimalCosetRep_bruhatLE cs J w
  let _ : Fintype I := Fintype.ofFinite I
  have hcard_eq : Cardinal.mk (affineBruhatUnion D k htame J w) = Cardinal.mk k := by
    rw [Cardinal.mk_congr (affineBruhatUnionEquivSigma D k htame J w)]
    apply le_antisymm
    · rw [Cardinal.mk_sigma]
      have hterm : ∀ u : I, Cardinal.mk (Fin (cs.length u.1) → k) ≤ Cardinal.mk k := fun u => by
        have hpow : Cardinal.mk (Fin (cs.length u.1) → k) = Cardinal.mk k ^ cs.length u.1 := by
          simp [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.power_natCast]
        rw [hpow]
        rcases eq_or_ne (cs.length u.1) 0 with h0 | hne
        · rw [h0, pow_zero]; exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero k)
        · exact (Cardinal.power_nat_eq (Cardinal.aleph0_le_mk k) (Nat.pos_of_ne_zero hne)).le
      calc Cardinal.sum (fun u : I => Cardinal.mk (Fin (cs.length u.1) → k))
          ≤ Cardinal.sum (fun _ : I => Cardinal.mk k) := Cardinal.sum_le_sum _ _ hterm
        _ = Cardinal.lift.{v, 0} (Cardinal.mk I) * Cardinal.mk k := by
            rw [Cardinal.sum_const, Cardinal.lift_uzero]
        _ ≤ Cardinal.mk k := by
          have hI : Cardinal.lift.{v, 0} (Cardinal.mk I) ≤ Cardinal.aleph0 := by
            have hlt : Cardinal.mk I < Cardinal.aleph0 := Cardinal.lt_aleph0_of_finite I
            exact (Cardinal.lift_le.mpr hlt.le).trans_eq Cardinal.lift_aleph0
          exact (Cardinal.mul_le_max _ _).trans (max_le (max_le (hI.trans (Cardinal.aleph0_le_mk k))
            le_rfl) (Cardinal.aleph0_le_mk k))
    · let u0 : I := ⟨cs.minimalCosetRep J w, cs.isMinimalCosetRep_minimalCosetRep J w,
        cs.bruhatLE_refl _⟩
      have hfin_pos : 0 < cs.length u0.1 := hpos
      let inj : k → Σ u : I, (Fin (cs.length u.1) → k) :=
        fun c => ⟨u0, fun _ => c⟩
      have hinj : Function.Injective inj := fun c₁ c₂ h => by
        have hf : (fun _ : Fin (cs.length u0.1) => c₁) = fun _ => c₂ := by
          simpa [inj] using h
        exact congrFun hf ⟨0, hfin_pos⟩
      exact Cardinal.mk_le_of_injective hinj
  exact Cardinal.eq.mp hcard_eq

/-- For `cs.minimalCosetRep J w = 1`, the affine Bruhat union is a singleton (`Unique`). -/
theorem nonempty_unique_affineBruhatUnion_of_length_zero (D : t.ChevalleyDatum ht) (k : Type v)
    [Field k] (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice))
    (J : Set (Option (Fin t.rank))) (w : (affineCoxeterMatrix t ht).Group)
    (h0 : (affineCoxeterMatrix t ht).toCoxeterSystem.length
      ((affineCoxeterMatrix t ht).toCoxeterSystem.minimalCosetRep J w) = 0) :
    Nonempty (affineBruhatUnion D k htame J w ≃ Unit) := by
  let cs := (affineCoxeterMatrix t ht).toCoxeterSystem
  have hmin1 : cs.minimalCosetRep J w = 1 := cs.length_eq_zero_iff.mp h0
  let I := {u : (affineCoxeterMatrix t ht).Group //
    cs.IsMinimalCosetRep J u ∧ cs.BruhatLE u (cs.minimalCosetRep J w)}
  let u0 : I := ⟨1, cs.isMinimalCosetRep_one J, hmin1.symm ▸ cs.bruhatLE_refl 1⟩
  have hu0 : ∀ u : I, u = u0 := fun ⟨u, _, hu⟩ => Subtype.ext (by
    rw [hmin1] at hu
    exact cs.bruhatLE_one_iff.mp hu)
  have hlen0 : cs.length u0.1 = 0 := cs.length_one
  let e1 : (Σ u : I, (Fin (cs.length u.1) → k)) ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨u0, fun i => absurd i.2 (by omega)⟩
      left_inv := fun ⟨u, f⟩ => by
        dsimp only
        have hu : u = u0 := hu0 u
        subst hu
        congr 1
        funext i
        exact absurd i.2 (by omega)
      right_inv := fun _ => rfl }
  exact ⟨(affineBruhatUnionEquivSigma D k htame J w).trans e1⟩

end AffineBruhatBijection

end AlgebraicGeometry.Parahoric
