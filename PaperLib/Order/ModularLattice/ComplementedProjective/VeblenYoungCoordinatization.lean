module

public import PaperLib.Order.Lattice.AtomisticModular
public import PaperLib.Order.ModularLattice.ComplementedProjective.ArguesianProjectiveGeometry
public import Mathlib.Algebra.Field.Defs

import PaperLib.Order.ModularLattice.ComplementedProjective.ProjectiveCoordinatization
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.KrullDimension
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LittleWedderburn

/-!
# Veblen–Young Coordinatization for Finite Modular Lattices

Proves the finite Veblen–Young–Wedderburn coordinatization theorem for irreducible finite
synthetic projective geometries of lattice rank strictly greater than `3`, derives its
consequences for finite simple complemented modular lattices and the factorization of arbitrary
finite complemented modular lattices into Boolean atoms and projective subspace factors (with
every factor of rank `> 3` isomorphic to a finite vector-space submodule lattice), and proves
base converse and sharpness theorems under standard Lean axioms.

## Main definitions

None (all results are stated directly on `Order.ProjectiveGeometry`,
`Order.ProjectiveGeometry.Subspace`, and `Submodule`).

## Main results

* `PaperLib.Order.ProjectiveGeometry.finite_height_gt_three_iso_submodule`
* `PaperLib.Order.IsSimpleLattice.finite_height_gt_three_iso_submodule`
* `PaperLib.Order.ComplementedModular.finite_directProduct_bool_submodule_ge_four`
* `PaperLib.Order.ProjectiveGeometry.submodule_isAtomistic`
* `PaperLib.Order.ProjectiveGeometry.submodule_irreducible_finite`
* `PaperLib.Order.ProjectiveGeometry.fin_four_bool_reducible_height_four`
* `PaperLib.Order.ProjectiveGeometry.moulton_rank_three_not_iso_submodule`

## References

* Garrett Birkhoff, *Lattice Theory*, 3rd ed., AMS Colloquium Publications 25 (1967),
  Ch. IV.6 Theorem 10 and Ch. VIII.9 Theorem 20.
* Oswald Veblen and John Wesley Young, *Projective Geometry*, Vol. I, Ginn & Co. (1910),
  Assumption A and Ch. VI.
* J. H. Maclagan-Wedderburn, "A theorem on finite algebras",
  *Trans. Amer. Math. Soc.* 6 (1905), 349–352.
* Emil Artin, *Geometric Algebra*, Interscience (1957), Ch. II.
* Claude-Alain Faure and Alfred Frölicher, *Modern Projective Geometry*, Kluwer (2000), Ch. 6 & 10.
-/

public section

universe u

private lemma finiteDimensionalOrder_of_finite (L : Type*) [Preorder L] [BoundedOrder L]
    [Finite L] : FiniteDimensionalOrder L := by
  let _ := Fintype.ofFinite L
  exact _root_.Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
    ⟨_root_.Order.krullDim_ne_bot_iff.mpr ⟨⊥⟩,
      ne_top_of_lt (_root_.Order.krullDim_lt_coe_iff.mpr fun s ↦ s.length_lt_card)⟩

private lemma rank_top_eq_of_orderIso {L₁ L₂ : Type*} [PartialOrder L₁] [BoundedOrder L₁]
    [PartialOrder L₂] [BoundedOrder L₂] (e : L₁ ≃o L₂) :
    PaperLib.Order.rank (⊤ : L₁) = PaperLib.Order.rank (⊤ : L₂) := by
  simp only [PaperLib.Order.rank_def]
  rw [← e.map_top, _root_.Order.height_orderIso]

namespace PaperLib.Order.ProjectiveGeometry

private def submoduleDivisionRingToFieldOrderIso (D : Type u) [instD : DivisionRing D]
    (hcomm : ∀ a b : D, a * b = b * a) (m : ℕ) :
    let _ : Field D := { instD with mul_comm := hcomm }
    @Submodule D (Fin m → D) instD.toSemiring _ _ ≃o Submodule D (Fin m → D) := by
  let _ : Field D := { instD with mul_comm := hcomm }
  exact
    { toFun := fun M ↦
        { carrier := M.carrier
          add_mem' := M.add_mem'
          zero_mem' := M.zero_mem'
          smul_mem' := M.smul_mem' }
      invFun := fun M ↦
        { carrier := M.carrier
          add_mem' := M.add_mem'
          zero_mem' := M.zero_mem'
          smul_mem' := M.smul_mem' }
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }

/-- **Finite Veblen–Young–Wedderburn Coordinatization Theorem**: every irreducible finite
synthetic projective geometry `G` whose subspace lattice has `Order.rank ⊤ > 3` (projective
dimension at least `3`) is coordinatized by a finite field `F` and an integer `m > 3` equal to
`Order.rank (⊤ : Subspace G)` such that `Subspace G` is order-isomorphic to
`Submodule F (Fin m → F)`.

Literature citations:
- Garrett Birkhoff, *Lattice Theory*, 3rd ed., AMS Colloquium Publications 25 (1967),
  Ch. IV.6 Theorem 10 and Ch. VIII.9 Theorem 20;
- Oswald Veblen and John Wesley Young, *Projective Geometry*, Vol. I, Ginn & Co. (1910),
  Assumption A and Ch. VI;
- J. H. Maclagan-Wedderburn, "A theorem on finite algebras",
  *Trans. Amer. Math. Soc.* 6 (1905), 349–352. -/
theorem finite_height_gt_three_iso_submodule
    {P : Type u} [Finite P] (G : _root_.Order.ProjectiveGeometry P) (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G)) :
    ∃ (F : Type u) (_ : Field F) (_ : Fintype F) (m : ℕ),
      3 < m ∧ m = PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G) ∧
        Nonempty (_root_.Order.ProjectiveGeometry.Subspace G ≃o Submodule F (Fin m → F)) := by
  have hfinSub : Finite (_root_.Order.ProjectiveGeometry.Subspace G) :=
    Finite.of_injective (SetLike.coe : _root_.Order.ProjectiveGeometry.Subspace G → Set P)
      SetLike.coe_injective
  let _ : FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G) :=
    finiteDimensionalOrder_of_finite (_root_.Order.ProjectiveGeometry.Subspace G)
  obtain ⟨D, instD, m, hm3, hmeq, hfinD_imp, ⟨eD⟩⟩ :=
    PaperLib.Order.ProjectiveGeometry.veblenYoung_divisionRing_coordinatization G hG hht
  have : Finite D := hfinD_imp ‹Finite P›
  let _ : Fintype D := Fintype.ofFinite D
  have hfield : IsField D := Finite.isDomain_to_isField D
  let instF : Field D := { instD with mul_comm := hfield.mul_comm }
  exact ⟨D, instF, ‹Fintype D›, m, hm3, hmeq,
    ⟨eD.trans (submoduleDivisionRingToFieldOrderIso D hfield.mul_comm m)⟩⟩

private lemma span_singleton_isAtom {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {v : V} (hv : v ≠ 0) : IsAtom (Submodule.span K {v}) := by
  refine ⟨Submodule.span_singleton_eq_bot.not.mpr hv, fun U hU ↦ ?_⟩
  by_contra hbot
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hU.le huU)
  have hc0 : c ≠ 0 := fun h ↦ hu0 (by rw [h, zero_smul] at hc; exact hc.symm)
  have hvU : v ∈ U := by
    have heq : c⁻¹ • u = v := by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    exact heq ▸ U.smul_mem c⁻¹ huU
  exact hU.ne (le_antisymm hU.le ((Submodule.span_singleton_le_iff_mem v U).mpr hvU))

private lemma span_singleton_eq_of_atom {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {A : Submodule K V} (hA : IsAtom A) {v : V} (hv : v ∈ A) (hv0 : v ≠ 0) :
    A = Submodule.span K {v} :=
  ((hA.le_iff_eq (Submodule.span_singleton_eq_bot.not.mpr hv0)).mp
    ((Submodule.span_singleton_le_iff_mem v A).mpr hv)).symm

private lemma submodule_krullDim_eq (F : Type u) [DivisionRing F] (m : ℕ) :
    _root_.Order.krullDim (Submodule F (Fin m → F)) = m := by
  have hlen : Module.length F (Fin m → F) = m := by
    rw [Module.length_pi, Module.length_eq_one_iff.mpr inferInstance]
    simp
  rw [← Module.coe_length, hlen]
  rfl

private lemma submodule_rank_top_eq (F : Type u) [DivisionRing F] (m : ℕ) :
    PaperLib.Order.rank (⊤ : Submodule F (Fin m → F)) = m := by
  have hkrull := submodule_krullDim_eq F m
  have hfin : FiniteDimensionalOrder (Submodule F (Fin m → F)) :=
    _root_.Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
      ⟨_root_.Order.krullDim_ne_bot_iff.mpr ⟨⊥⟩, by
        rw [hkrull]
        exact fun h ↦ ENat.natCast_ne_top m (WithBot.coe_inj.mp (h.trans WithBot.coe_top.symm))⟩
  have hcoe : ((PaperLib.Order.rank (⊤ : Submodule F (Fin m → F)) : ℕ∞) : WithBot ℕ∞) =
      ((m : ℕ∞) : WithBot ℕ∞) := by
    rw [PaperLib.Order.coe_rank, _root_.Order.height_top_eq_krullDim, hkrull]
    rfl
  exact_mod_cast hcoe

/-- The submodule lattice `Submodule F (Fin m → F)` over a division ring `F` is atomistic. -/
theorem submodule_isAtomistic (F : Type u) [DivisionRing F] (m : ℕ) :
    IsAtomistic (Submodule F (Fin m → F)) := by
  have hkrull := submodule_krullDim_eq F m
  have hfin : FiniteDimensionalOrder (Submodule F (Fin m → F)) :=
    _root_.Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
      ⟨_root_.Order.krullDim_ne_bot_iff.mpr ⟨⊥⟩, by
        rw [hkrull]
        exact fun h ↦ ENat.natCast_ne_top m (WithBot.coe_inj.mp (h.trans WithBot.coe_top.symm))⟩
  exact _root_.Order.isAtomistic_iff_complemented_of_finiteDimensionalOrder.mpr
    ⟨Submodule.exists_isCompl⟩

/-- **Finite Submodule Lattice Converse** (standard Lean axioms): for any finite field `F` and
`m ≥ 2`, `Submodule F (Fin m → F)` is finite, simple, of `Order.rank ⊤ = m`, and its associated
projective geometry of atoms is irreducible. -/
theorem submodule_irreducible_finite (F : Type u) [Field F] [Finite F]
    (m : ℕ) (hm : 2 ≤ m) :
    let _ : IsAtomistic (Submodule F (Fin m → F)) := submodule_isAtomistic F m
    Finite (Submodule F (Fin m → F)) ∧
      (_root_.Order.ProjectiveGeometry.ofLattice (Submodule F (Fin m → F))).IsIrreducible ∧
      _root_.IsSimpleLattice (Submodule F (Fin m → F)) ∧
      PaperLib.Order.rank (⊤ : Submodule F (Fin m → F)) = m := by
  let _ : IsAtomistic (Submodule F (Fin m → F)) := submodule_isAtomistic F m
  have hfin : Finite (Submodule F (Fin m → F)) :=
    Finite.of_injective (SetLike.coe : Submodule F (Fin m → F) → Set (Fin m → F))
      SetLike.coe_injective
  have hfinDim : FiniteDimensionalOrder (Submodule F (Fin m → F)) :=
    finiteDimensionalOrder_of_finite (Submodule F (Fin m → F))
  let idx0 : Fin m := ⟨0, by omega⟩
  let e0 : Fin m → F := Pi.single idx0 1
  have he0 : e0 ≠ 0 := fun h ↦ by simpa [e0] using congrFun h idx0
  have hnt : Nontrivial (Submodule F (Fin m → F)) :=
    ⟨⟨⊥, ⊤, fun h ↦ by
      have hmem : e0 ∈ (⊥ : Submodule F (Fin m → F)) :=
        h ▸ (Submodule.mem_top : e0 ∈ (⊤ : Submodule F (Fin m → F)))
      exact he0 ((Submodule.mem_bot F).mp hmem)⟩⟩
  have hirr :
      (_root_.Order.ProjectiveGeometry.ofLattice (Submodule F (Fin m → F))).IsIrreducible := by
    rw [_root_.Order.ProjectiveGeometry.isIrreducible_iff]
    refine ⟨⟨⟨Submodule.span F {e0}, span_singleton_isAtom he0⟩⟩, fun p q hpq ↦ ?_⟩
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot p.2.1
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot q.2.1
    have hp_eq := span_singleton_eq_of_atom p.2 hv hv0
    have hq_eq := span_singleton_eq_of_atom q.2 hw hw0
    have hvw0 : v + w ≠ 0 := fun hsum ↦ hpq (Subtype.ext <| by
      have hw_p : w ∈ p.1 := (eq_neg_of_add_eq_zero_right hsum) ▸ p.1.neg_mem hv
      exact (span_singleton_eq_of_atom p.2 hw_p hw0).trans hq_eq.symm)
    refine ⟨⟨Submodule.span F {v + w}, span_singleton_isAtom hvw0⟩,
      (_root_.Order.ProjectiveGeometry.mem_ofLattice_line p q _).mpr
        ((Submodule.span_singleton_le_iff_mem (v + w) (p.1 ⊔ q.1)).mpr
          (Submodule.mem_sup.mpr ⟨v, hv, w, hw, rfl⟩)), fun hrp ↦ ?_, fun hrq ↦ ?_⟩
    · have hm_mem : v + w ∈ p.1 :=
        congrArg Subtype.val hrp ▸ Submodule.mem_span_singleton_self _
      exact hpq (Subtype.ext
        ((span_singleton_eq_of_atom p.2 (by simpa using p.1.sub_mem hm_mem hv) hw0).trans
          hq_eq.symm))
    · have hm_mem : v + w ∈ q.1 :=
        congrArg Subtype.val hrq ▸ Submodule.mem_span_singleton_self _
      exact hpq (Subtype.ext
        (hp_eq.trans
          (span_singleton_eq_of_atom q.2 (by simpa using q.1.sub_mem hm_mem hw) hv0).symm))
  have hsimp : _root_.IsSimpleLattice (Submodule F (Fin m → F)) :=
    _root_.Order.IsSimpleLattice.isIrreducible_ofLattice.mpr hirr
  exact ⟨hfin, hirr, hsimp, submodule_rank_top_eq F m⟩

/-- Positive instantiation at `F = ZMod 2`, `m = 4`: `Submodule (ZMod 2) (Fin 4 → ZMod 2)` is
finite, simple, irreducible as a projective geometry of atoms, and has rank `4 > 3`. -/
private theorem submodule_zmod_two_fin_four_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : IsAtomistic (Submodule (ZMod 2) (Fin 4 → ZMod 2)) :=
      submodule_isAtomistic (ZMod 2) 4
    Finite (Submodule (ZMod 2) (Fin 4 → ZMod 2)) ∧
      (_root_.Order.ProjectiveGeometry.ofLattice
        (Submodule (ZMod 2) (Fin 4 → ZMod 2))).IsIrreducible ∧
      _root_.IsSimpleLattice (Submodule (ZMod 2) (Fin 4 → ZMod 2)) ∧
      3 < PaperLib.Order.rank (⊤ : Submodule (ZMod 2) (Fin 4 → ZMod 2)) ∧
      PaperLib.Order.rank (⊤ : Submodule (ZMod 2) (Fin 4 → ZMod 2)) = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hfin, hirr, hsimp, hrk⟩ := submodule_irreducible_finite (ZMod 2) 4 (by omega)
  exact ⟨hfin, hirr, hsimp, by omega, hrk⟩

/-- **Sharpness of Irreducibility (`Fin 4 → Bool`)** (standard Lean axioms): `Fin 4 → Bool` is a
finite complemented modular atomistic lattice of rank `4 > 3`, yet it is not simple, its projective
geometry of atoms is reducible, and it is not order-isomorphic to any `Submodule F (Fin m → F)`. -/
theorem fin_four_bool_reducible_height_four :
    Finite (Fin 4 → Bool) ∧ ComplementedLattice (Fin 4 → Bool) ∧
      IsModularLattice (Fin 4 → Bool) ∧ IsAtomistic (Fin 4 → Bool) ∧
      PaperLib.Order.rank (⊤ : Fin 4 → Bool) = 4 ∧ 3 < PaperLib.Order.rank (⊤ : Fin 4 → Bool) ∧
      ¬ (_root_.Order.ProjectiveGeometry.ofLattice (Fin 4 → Bool)).IsIrreducible ∧
      ¬ _root_.IsSimpleLattice (Fin 4 → Bool) ∧
      ¬ ∃ (F : Type) (_ : Field F) (_ : Fintype F) (m : ℕ),
        Nonempty ((Fin 4 → Bool) ≃o Submodule F (Fin m → F)) := by
  have hfin : Finite (Fin 4 → Bool) := inferInstance
  have hcompl : ComplementedLattice (Fin 4 → Bool) := inferInstance
  have hmod : IsModularLattice (Fin 4 → Bool) := inferInstance
  have hatom : IsAtomistic (Fin 4 → Bool) := inferInstance
  have hfinDim : FiniteDimensionalOrder (Fin 4 → Bool) :=
    finiteDimensionalOrder_of_finite (Fin 4 → Bool)
  have hfinBool : FiniteDimensionalOrder Bool := finiteDimensionalOrder_of_finite Bool
  have hpi := _root_.Order.GanterMeasureArguesian.rank_pi_eq_sum (fun _ : Fin 4 ↦ Bool)
  have hrkBool : PaperLib.Order.rank (⊤ : Bool) = 1 := by
    have h := (PaperLib.Order.covBy_iff_le_and_rank_eq_add_one.mp (by decide : (⊥ : Bool) ⋖ ⊤)).2
    change PaperLib.Order.rank (⊤ : Bool) = PaperLib.Order.rank (⊥ : Bool) + 1 at h
    rw [PaperLib.Order.rank_bot, zero_add] at h
    exact h
  have hrk4 : PaperLib.Order.rank (⊤ : Fin 4 → Bool) = 4 := by
    rw [hpi.2.2.2, Finset.sum_congr rfl fun _ _ ↦ hrkBool]
    simp
  have hnot_simp : ¬ _root_.IsSimpleLattice (Fin 4 → Bool) := fun h ↦ by
    let π := Pi.evalLatticeHom (α := fun _ : Fin 4 ↦ Bool) 0
    rcases h (LatticeCon.ker π) with hbot | htop
    · have hker : LatticeCon.ker π (fun _ ↦ false) (fun i ↦ decide (i = 1)) := rfl
      rw [hbot, LatticeCon.bot_apply] at hker
      simpa using congrFun hker 1
    · have hker : LatticeCon.ker π (fun _ ↦ false) (fun _ ↦ true) := by rw [htop]; trivial
      cases hker
  have hnot_irr : ¬ (_root_.Order.ProjectiveGeometry.ofLattice (Fin 4 → Bool)).IsIrreducible :=
    fun h ↦ hnot_simp (_root_.Order.IsSimpleLattice.isIrreducible_ofLattice.mpr h)
  have hnot_iso : ¬ ∃ (F : Type) (_ : Field F) (_ : Fintype F) (m : ℕ),
      Nonempty ((Fin 4 → Bool) ≃o Submodule F (Fin m → F)) := by
    rintro ⟨F, _, _, m, ⟨e⟩⟩
    have hm4 : m = 4 := by
      have heq := (rank_top_eq_of_orderIso e).symm.trans hrk4
      rw [submodule_rank_top_eq F m] at heq
      exact heq
    obtain ⟨_, _, hsimp, _⟩ := submodule_irreducible_finite F m (by omega)
    exact hnot_simp ((_root_.Order.isSimpleLattice_iff_of_orderIso e).mpr hsimp)
  exact ⟨hfin, hcompl, hmod, hatom, hrk4, by omega, hnot_irr, hnot_simp, hnot_iso⟩

/-- **Sharpness of Rank `3 < rank` (Moulton Plane)** (standard Lean axioms):
`moultonProjectiveGeometry` is irreducible and `MoultonProjSubspace` has rank `3`, yet
`MoultonProjSubspace` is not order-isomorphic to any `Submodule F (Fin m → F)`. -/
theorem moulton_rank_three_not_iso_submodule :
    _root_.Order.GanterMeasureArguesian.moultonProjectiveGeometry.IsIrreducible ∧
      PaperLib.Order.rank (⊤ : _root_.Order.GanterMeasureArguesian.MoultonProjSubspace) = 3 ∧
      ¬ ∃ (F : Type) (_ : Field F) (m : ℕ),
        Nonempty (_root_.Order.GanterMeasureArguesian.MoultonProjSubspace ≃o
          Submodule F (Fin m → F)) := by
  have hw := _root_.Order.GanterMeasureArguesian.moultonProjSubspace_nonArguesian_rank_three_witness
  obtain ⟨hnt, _, _, _, _, hfin, _, hrk, hsimp, hnot_arg⟩ := hw
  let _ : Nontrivial _root_.Order.GanterMeasureArguesian.MoultonProjSubspace := hnt
  let _ : FiniteDimensionalOrder _root_.Order.GanterMeasureArguesian.MoultonProjSubspace := hfin
  have hirr : _root_.Order.GanterMeasureArguesian.moultonProjectiveGeometry.IsIrreducible :=
    (_root_.Order.ProjectiveGeometry.isSimpleLattice_subspace_iff
      _root_.Order.GanterMeasureArguesian.moultonProjectiveGeometry).mpr hsimp
  have hnot_iso : ¬ ∃ (F : Type) (_ : Field F) (m : ℕ),
      Nonempty (_root_.Order.GanterMeasureArguesian.MoultonProjSubspace ≃o
        Submodule F (Fin m → F)) := by
    rintro ⟨F, _, m, ⟨e⟩⟩
    have harg_sub :=
      (_root_.Order.GanterMeasureArguesian.submoduleLattice_isArguesian_desargues F (Fin m → F)).1
    exact hnot_arg
      ((_root_.Order.GanterMeasureArguesian.OrderIso.isArguesianLattice_iff e).mpr harg_sub)
  exact ⟨hirr, hrk, hnot_iso⟩

end PaperLib.Order.ProjectiveGeometry

namespace PaperLib.Order.IsSimpleLattice

/-- **Finite Simple Complemented Modular Lattice Coordinatization**: every finite simple
complemented modular lattice `L` of `Order.rank ⊤ > 3` is order-isomorphic to
`Submodule F (Fin m → F)` for a finite field `F` and `m = Order.rank (⊤ : L) > 3`. -/
theorem finite_height_gt_three_iso_submodule
    {L : Type u} [Lattice L] [BoundedOrder L] [IsModularLattice L] [ComplementedLattice L]
    [Finite L] (hsimp : _root_.IsSimpleLattice L) (hht : 3 < PaperLib.Order.rank (⊤ : L)) :
    ∃ (F : Type u) (_ : Field F) (_ : Fintype F) (m : ℕ),
      3 < m ∧ m = PaperLib.Order.rank (⊤ : L) ∧ Nonempty (L ≃o Submodule F (Fin m → F)) := by
  let _ : FiniteDimensionalOrder L := finiteDimensionalOrder_of_finite L
  let _ : WellFoundedLT L := _root_.Order.wellFoundedLT_of_finiteDimensionalOrder
  let _ : WellFoundedGT L := _root_.Order.wellFoundedGT_of_finiteDimensionalOrder
  let _ : Nontrivial L := ⟨⟨⊥, ⊤, fun h ↦ by rw [← h, PaperLib.Order.rank_bot] at hht; omega⟩⟩
  let _ : IsAtomistic L :=
    _root_.Order.isAtomistic_iff_complemented_of_finiteDimensionalOrder.mpr ‹_›
  let G := _root_.Order.ProjectiveGeometry.ofLattice L
  have hG : G.IsIrreducible := _root_.Order.IsSimpleLattice.isIrreducible_ofLattice.mp hsimp
  let e : L ≃o _root_.Order.ProjectiveGeometry.Subspace G :=
    _root_.Order.ProjectiveGeometry.subspaceOrderIso (L := L)
  have hrk : PaperLib.Order.rank (⊤ : L) =
      PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G) :=
    rank_top_eq_of_orderIso e
  obtain ⟨F, _, _, m, hm3, hmeq, ⟨e'⟩⟩ :=
    PaperLib.Order.ProjectiveGeometry.finite_height_gt_three_iso_submodule.{u} G hG (hrk ▸ hht)
  exact ⟨F, ‹_›, ‹_›, m, hm3, hmeq.trans hrk.symm, ⟨e.trans e'⟩⟩

end PaperLib.Order.IsSimpleLattice

namespace PaperLib.Order.ComplementedModular

/-- **Finite Complemented Modular Lattice Decomposition**: every finite complemented modular
lattice `L` is order-isomorphic to a finite direct product `(ιB → Bool) × ∀ i : ιP, Subspace (G i)`
of a Boolean cube and simple finite-dimensional irreducible projective subspace lattices of rank
`≥ 2`, where each projective factor either has rank `≤ 3` (lines or projective planes) or has
rank `> 3` and is order-isomorphic to `Submodule F (Fin m → F)` for a finite field `F` and
`m = Order.rank (⊤ : Subspace (G i))`. -/
theorem finite_directProduct_bool_submodule_ge_four
    {L : Type u} [Lattice L] [BoundedOrder L] [IsModularLattice L] [ComplementedLattice L]
    [Finite L] :
    ∃ (ιB : Type u) (_ : Fintype ιB) (ιP : Type u) (_ : Fintype ιP) (P : ιP → Type u)
      (G : ∀ i : ιP, _root_.Order.ProjectiveGeometry (P i)),
      (∀ i : ιP, Finite (P i) ∧ (G i).IsIrreducible ∧
        FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace (G i)) ∧
        _root_.IsSimpleLattice (_root_.Order.ProjectiveGeometry.Subspace (G i)) ∧
        2 ≤ PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace (G i)) ∧
        (PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace (G i)) ≤ 3 ∨
          ∃ (F : Type u) (_ : Field F) (_ : Fintype F) (m : ℕ),
            3 < m ∧ m = PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace (G i)) ∧
            Nonempty (_root_.Order.ProjectiveGeometry.Subspace (G i) ≃o
              Submodule F (Fin m → F)))) ∧
      Nonempty (L ≃o (ιB → Bool) × ∀ i : ιP, _root_.Order.ProjectiveGeometry.Subspace (G i)) := by
  classical
  let _ : FiniteDimensionalOrder L := finiteDimensionalOrder_of_finite L
  obtain ⟨_, _, ι, _, P₀, G₀, hcomp, ⟨e₀⟩, _⟩ :=
    _root_.Order.GanterMeasureArguesian.complementedModular_atomic_directProduct.{u} (L := L)
  let S : ι → Type u := fun c ↦ _root_.Order.ProjectiveGeometry.Subspace (G₀ c)
  have hfin_pi : Finite (∀ c : ι, S c) := Finite.of_equiv L e₀.toEquiv
  have hfinP : ∀ c : ι, Finite (P₀ c) := fun c ↦ by
    have hfinS : Finite (S c) :=
      Finite.of_injective (fun x : S c ↦ Function.update (fun y : ι ↦ (⊥ : S y)) c x)
        fun U V h ↦ by simpa using congrFun h c
    exact Finite.of_injective _ (_root_.Order.ProjectiveGeometry.Subspace.atomOfPoint_injective
      (G := G₀ c))
  let ιB : Type u := {c : ι // PaperLib.Order.rank (⊤ : S c) = 1}
  let ιP : Type u := {c : ι // 2 ≤ PaperLib.Order.rank (⊤ : S c)}
  let eB : ∀ b : ιB, S b.1 ≃o Bool := fun b ↦
    Classical.choice (by
      rcases (hcomp b.1).2.2.2.2.2.2 with ⟨_, hbool⟩ | ⟨h2, _⟩
      · exact hbool
      · have := b.2; omega)
  let eSplit : (∀ c : ι, S c) ≃o (ιB → Bool) × ∀ i : ιP, S i.1 :=
    { toFun := fun f ↦ (fun b ↦ eB b (f b.1), fun i ↦ f i.1)
      invFun := fun p c ↦
        if h1 : PaperLib.Order.rank (⊤ : S c) = 1 then (eB ⟨c, h1⟩).symm (p.1 ⟨c, h1⟩)
        else p.2 ⟨c, by
          rcases (hcomp c).2.2.2.2.2.2 with ⟨h, _⟩ | ⟨h, _⟩
          · exact (h1 h).elim
          · exact h⟩
      left_inv := fun f ↦ funext fun c ↦ by
        by_cases h1 : PaperLib.Order.rank (⊤ : S c) = 1
        · simp [h1]
        · simp [h1]
      right_inv := fun ⟨g, h⟩ ↦ Prod.ext
        (funext fun ⟨c, hc⟩ ↦ by
          simp only [hc, ↓reduceDIte]
          exact (eB ⟨c, hc⟩).apply_symm_apply (g ⟨c, hc⟩))
        (funext fun ⟨c, hc⟩ ↦ by
          have h1 : PaperLib.Order.rank (⊤ : S c) ≠ 1 := by omega
          simp only [h1, ↓reduceDIte])
      map_rel_iff' := fun {f₁ f₂} ↦ by
        change ((∀ b : ιB, eB b (f₁ b.1) ≤ eB b (f₂ b.1)) ∧ ∀ i : ιP, f₁ i.1 ≤ f₂ i.1) ↔
          ∀ c : ι, f₁ c ≤ f₂ c
        refine ⟨fun ⟨hb, hp⟩ c ↦ ?_, fun hf ↦ ⟨fun b ↦ (eB b).map_rel_iff.mpr (hf b.1),
          fun i ↦ hf i.1⟩⟩
        rcases (hcomp c).2.2.2.2.2.2 with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact (eB ⟨c, h1⟩).map_rel_iff.mp (hb ⟨c, h1⟩)
        · exact hp ⟨c, h2⟩ }
  refine ⟨ιB, inferInstance, ιP, inferInstance, fun i ↦ P₀ i.1, fun i ↦ G₀ i.1, fun i ↦ ?_,
    ⟨e₀.trans eSplit⟩⟩
  refine ⟨hfinP i.1, (hcomp i.1).1, (hcomp i.1).2.1, (hcomp i.1).2.2.1, i.2, ?_⟩
  by_cases h3 : PaperLib.Order.rank (⊤ : S i.1) ≤ 3
  · exact Or.inl h3
  · exact Or.inr (PaperLib.Order.ProjectiveGeometry.finite_height_gt_three_iso_submodule.{u}
      (G₀ i.1) (hcomp i.1).1 (by omega))

end PaperLib.Order.ComplementedModular
