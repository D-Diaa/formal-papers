module

public import PaperLib.LinearAlgebra.IntegralLattice.DeepHole.CoarseCovering
public import PaperLib.LinearAlgebra.IntegralLattice.DeepHole.NiemeierAlcove
public import PaperLib.LinearAlgebra.IntegralLattice.DualScaling
public import PaperLib.LinearAlgebra.IntegralLattice.LeechDeepHole
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Niemeier

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Isometry
import TauCeti.LinearAlgebra.RootSystem.Alcove
import TauCeti.LinearAlgebra.RootSystem.Positive
import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Alcove

/-!
# Alcove Rigidity and Uniqueness of Leech Deep Holes

This module proves the uniform alcove-rigidity and classification theorems for norm-`2` deep holes
of `TauCeti.leechLattice` that admit a positive convex combination of nearest lattice vectors:

1. **Alcove rigidity (`alcoveRigidity_of_convexRelation`)**: Given a norm-`2` deep hole `w` with a
   nonempty positive convex combination of nearest lattice vectors
   `S(w) = {x ∈ Λ | ⟨x - w, x - w⟩ = 2}`, any isometry `e : Isometry Λ^{[w]} r.lattice` maps a
   dual generator `u₀ ∈ Λ` (with `Λ = (Λ^{[w]})^{[u₀]}`) into the unique alcove center `z_r`
   modulo `W_aff(R_r)`. Consequently:
   - the exact order of `w` modulo `Λ` is `r.coxeterNumber`;
   - `S(w) - w` corresponds bijectively under `g ∘ e` to the affine simple roots of all components
     of `r`, spans `Fin 24 → ℚ`, and carries a strictly positive null-root convex combination;
   - `|S(w)| = 24 + r.components.length`.
2. **Connected component size bound**: Every subset of `S(w)` connected in the non-orthogonality
   graph `⟨a - w, b - w⟩ ≠ 0` has cardinality at most `1 + (r.componentType i).rank` for some
   irreducible component `i` of `r` (`exists_component_card_le_of_connected_nearestVectors`).
3. **Affine-isometry uniqueness**: Two norm-`2` deep holes admitting positive convex combinations
   have isometric Kneser vector neighbors `Λ^{[w₁]} ≃ Λ^{[w₂]}` if and only if they are equivalent
   modulo `Λ ⋊ O(Λ)` (`areEquivalentLeechDeepHoles_iff_of_convexRelation`).

## Main definitions

* `PaperLib.LinearAlgebra.IntegralLattice.DeepHole.nearestVectors`

## Main results

* `alcoveRigidity_of_convexRelation`: exact order, spanning, and cardinality of `nearestVectors w`.
* `exists_component_card_le_of_connected_nearestVectors`: connected-component size bound.
* `areEquivalentLeechDeepHoles_iff_of_convexRelation`: equivalence modulo `Λ ⋊ O(Λ)`.

## References

* J. H. Conway, R. A. Parker, and N. J. A. Sloane, *The covering radius of the Leech lattice*,
  Proc. R. Soc. Lond. A 380 (1982), 261–290, doi:10.1098/rspa.1982.0042.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer,
  1999, Ch. 23, doi:10.1007/978-1-4757-6568-7, ISBN 978-0-387-98585-5.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Springer, 2002, Ch. VI, §2.
-/

public section

namespace PaperLib.LinearAlgebra.IntegralLattice.DeepHole

open TauCeti TauCeti.IntegralLattice Matrix

/-- The set of nearest Leech lattice vectors at squared distance `2` from `w`. -/
def nearestVectors (w : Fin 24 → ℚ) : Set (Fin 24 → ℚ) :=
  {x | x ∈ leechLattice.carrier ∧ leechLattice.form (x - w) (x - w) = 2}

/-- Membership characterization for `nearestVectors`. -/
theorem mem_nearestVectors {w x : Fin 24 → ℚ} :
    x ∈ nearestVectors w ↔ x ∈ leechLattice.carrier ∧ leechLattice.form (x - w) (x - w) = 2 :=
  Iff.rfl

private def castRoot {r : RootfulNiemeierType} {i₁ i₂ : Fin r.components.length} (h : i₁ = i₂)
    (k : Fin (r.componentType i₁).numRoots) : Fin (r.componentType i₂).numRoots :=
  h ▸ k

private lemma componentRoot_castRoot {r : RootfulNiemeierType} {i₁ i₂ : Fin r.components.length}
    (h : i₁ = i₂) (k : Fin (r.componentType i₁).numRoots) :
    componentRoot r i₂ (castRoot h k) = componentRoot r i₁ k := by
  subst h
  rfl

/-- Core alcove-rigidity packaging for a norm-`2` deep hole `w` admitting a positive convex
combination of nearest lattice vectors. -/
private theorem alcoveRigidity_core {w : Fin 24 → ℚ}
    (hw : leechLattice.form w w = 2)
    (r : RootfulNiemeierType)
    (e : Isometry (vectorNeighbor leechLattice w ⟨2, by exact_mod_cast hw.symm⟩) r.lattice)
    (s : Finset (Fin 24 → ℚ)) (c : (Fin 24 → ℚ) → ℚ)
    (hs_ne : s.Nonempty)
    (hs_sub : ∀ x ∈ s, x ∈ leechLattice.carrier ∧ leechLattice.form (x - w) (x - w) = 2)
    (hc_pos : ∀ x ∈ s, 0 < c x)
    (hsum0 : ∑ x ∈ s, c x • (x - w) = 0) :
    (∀ m : ℕ, 0 < m → (m • w ∈ leechLattice.carrier ↔ r.coxeterNumber ∣ m)) ∧
    ∃ (u₀ : Fin 24 → ℚ) (g : Isometry r.lattice r.lattice)
      (q : ∀ i, Fin (r.componentType i).rank → ℚ),
      u₀ ∈ leechLattice.carrier ∧
      (∃ k : ℤ, leechLattice.form u₀ w = 1 / (r.coxeterNumber : ℚ) + (k : ℚ)) ∧
      leechLattice.carrier =
        vectorNeighborCarrier (vectorNeighbor leechLattice w ⟨2, by exact_mod_cast hw.symm⟩) u₀ ∧
      kerPairingSubmodule (vectorNeighbor leechLattice w ⟨2, by exact_mod_cast hw.symm⟩) u₀ =
        kerPairingSubmodule leechLattice w ∧
      q ∈ r.rootLattice.carrier ∧
      g (e u₀) + q = alcoveCenter r ∧
      (∀ x : Fin 24 → ℚ, x ∈ nearestVectors w ↔
        ∃ (i : Fin r.components.length)
          (a : Option ((r.componentType i).rationalBase (r.valid_componentType i)).support),
          have : Nonempty (Fin (r.componentType i).numRoots) :=
            nonempty_fin_numRoots _ (r.valid_componentType i)
          g (e (w - x)) = componentRoot r i
            (((r.componentType i).rationalBase (r.valid_componentType i)).affineSimpleRootIndex
              a)) := by
  classical
  let N := vectorNeighbor leechLattice w ⟨2, by exact_mod_cast hw.symm⟩
  obtain ⟨d, hd2, hd_mem, hd_min⟩ := exists_exact_order_of_norm_two hw
  have hd_pos : 0 < d := by omega
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  obtain ⟨u₀, hu₀_mem, ⟨ku₀, hku₀⟩, hΛeq, hkerN⟩ :=
    exists_dual_generator_of_exact_order hw hd_pos hd_mem hd_min
  have hroot_nonint (i : Fin r.components.length) (k : Fin (r.componentType i).numRoots) (m : ℤ) :
      ((r.componentType i).rationalRootSystem (r.valid_componentType i)).root' k (e u₀ i) ≠ m := by
    intro hm
    have hform : r.lattice.form (componentRoot r i k) (e u₀) = m := by
      rw [form_componentRoot, hm]
    have ha_mem : e.symm (componentRoot r i k) ∈ N.carrier :=
      (e.symm.apply_mem_carrier_iff _).mpr
        (r.rootLattice_carrier_le_lattice_carrier (componentRoot_mem_rootLattice r i k))
    have ha_ker : e.symm (componentRoot r i k) ∈ kerPairingSubmodule N u₀ := by
      rw [mem_kerPairingSubmodule_iff]
      refine ⟨ha_mem, m, ?_⟩
      rw [vectorNeighbor_form]
      have h1 := e.map_app (e.symm (componentRoot r i k)) u₀
      rw [e.apply_symm_apply, vectorNeighbor_form] at h1
      exact hform.symm.trans h1
    rw [hkerN, mem_kerPairingSubmodule_iff] at ha_ker
    have ha_Λ : e.symm (componentRoot r i k) ∈ leechLattice.carrier := ha_ker.1
    have ha_norm : leechLattice.form (e.symm (componentRoot r i k))
        (e.symm (componentRoot r i k)) = 2 := by
      have h1 := e.symm.map_app (componentRoot r i k) (componentRoot r i k)
      rw [vectorNeighbor_form] at h1
      exact h1.trans (form_componentRoot_self r i k)
    have ha_ne0 : e.symm (componentRoot r i k) ≠ 0 := by
      intro h0'
      rw [h0', map_zero] at ha_norm
      norm_num at ha_norm
    have h4 := four_le_norm_leechLattice ha_Λ ha_ne0
    rw [norm_apply] at h4
    linarith
  have haff (i : Fin r.components.length) :
      ∃ f ∈ ((r.componentType i).rationalRootSystem (r.valid_componentType i)).affineWeylGroup,
        have : Nonempty (Fin (r.componentType i).numRoots) :=
          nonempty_fin_numRoots _ (r.valid_componentType i)
        f (e u₀ i) ∈ RootPairing.fundamentalAlcove
          ((r.componentType i).rationalRootSystem (r.valid_componentType i))
          ((r.componentType i).rationalBase (r.valid_componentType i)) := by
    have : Nonempty (Fin (r.componentType i).numRoots) :=
      nonempty_fin_numRoots _ (r.valid_componentType i)
    exact RootPairing.exists_mem_affineWeylGroup_apply_mem_fundamentalAlcove
      ((r.componentType i).rationalBase (r.valid_componentType i)) (hroot_nonint i)
  choose f hf_mem hf_alc using haff
  have hf_decomp (i : Fin r.components.length) :=
    ((r.componentType i).rationalRootSystem
      (r.valid_componentType i)).mem_affineWeylGroup_iff.mp (hf_mem i)
  let g : Isometry r.lattice r.lattice :=
    niemeierWeylIsometry r (fun i ↦ (f i).linear) (fun i ↦ (hf_decomp i).1)
  let q : ∀ i, Fin (r.componentType i).rank → ℚ := fun i ↦ f i 0
  have hq_mem : q ∈ r.rootLattice.carrier := by
    rw [mem_pi_carrier_iff]
    intro i
    rw [← corootSpan_rationalRootSystem_eq_rootLattice_carrier _
      (r.isSimplyLaced_componentType i) (r.valid_componentType i)]
    exact (hf_decomp i).2
  let z := g (e u₀) + q
  have hz_eq (i : Fin r.components.length) : z i = f i (e u₀ i) := by
    change niemeierWeylIsometry r (fun i ↦ (f i).linear) (fun i ↦ (hf_decomp i).1) (e u₀) i +
      f i 0 = f i (e u₀ i)
    rw [niemeierWeylIsometry_apply]
    exact (AffineEquiv.apply_eq_linear_add (f i) (e u₀ i)).symm
  have hz_alc (i : Fin r.components.length) :
      have : Nonempty (Fin (r.componentType i).numRoots) :=
        nonempty_fin_numRoots _ (r.valid_componentType i)
      z i ∈ RootPairing.fundamentalAlcove
        ((r.componentType i).rationalRootSystem (r.valid_componentType i))
        ((r.componentType i).rationalBase (r.valid_componentType i)) := by
    rw [hz_eq i]
    exact hf_alc i
  have hpair_d_int {a : ∀ i, Fin (r.componentType i).rank → ℚ} (ha : a ∈ r.lattice.carrier) :
      ∃ m : ℤ, r.lattice.form a z = (m : ℚ) / (d : ℚ) := by
    have haN : e.symm (g.symm a) ∈ N.carrier :=
      (e.symm.apply_mem_carrier_iff _).mpr ((g.symm.apply_mem_carrier_iff _).mpr ha)
    rw [vectorNeighbor_carrier, mem_vectorNeighborCarrier_iff] at haN
    obtain ⟨y, hy, t, hyt⟩ := haN
    have hyΛ : y ∈ leechLattice.carrier := (mem_kerPairingSubmodule_iff _ _ _).mp hy |>.1
    obtain ⟨zy, hzy⟩ := Submodule.mem_one.mp (leechLattice.form_mem_one ⟨y, hyΛ⟩ ⟨u₀, hu₀_mem⟩)
    obtain ⟨zq, hzq⟩ := Submodule.mem_one.mp
      (r.lattice.form_mem_one ⟨a, ha⟩ ⟨q, r.rootLattice_carrier_le_lattice_carrier hq_mem⟩)
    have hgu : r.lattice.form a (g (e u₀)) = leechLattice.form (e.symm (g.symm a)) u₀ := by
      have h1 := g.symm.map_app a (g (e u₀))
      rw [g.symm_apply_apply] at h1
      have h2 := e.symm.map_app (g.symm a) (e u₀)
      rw [e.symm_apply_apply, vectorNeighbor_form] at h2
      exact h1.symm.trans h2.symm
    refine ⟨(d : ℤ) * (zy + t * ku₀ + zq) + t, ?_⟩
    rw [show r.lattice.form a z = r.lattice.form a (g (e u₀)) + r.lattice.form a q from
      map_add _ _ _, hgu, ← hyt, map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
      zsmul_eq_mul, leechLattice.isSymm.eq w u₀, hku₀]
    have hzy' : leechLattice.form y u₀ = (zy : ℚ) := by simpa [eq_intCast] using hzy.symm
    have hzq' : r.lattice.form a q = (zq : ℚ) := by simpa [eq_intCast] using hzq.symm
    rw [hzy', hzq']
    push_cast
    field_simp [hd0]
    ring
  have hsimple_ge (i : Fin r.components.length) {j : Fin (r.componentType i).numRoots}
      (hj : j ∈ ((r.componentType i).rationalBase (r.valid_componentType i)).support) :
      1 / (d : ℚ) ≤
        ((r.componentType i).rationalRootSystem (r.valid_componentType i)).root' j (z i) := by
    have : Nonempty (Fin (r.componentType i).numRoots) :=
      nonempty_fin_numRoots _ (r.valid_componentType i)
    obtain ⟨m, hm⟩ := hpair_d_int
      (r.rootLattice_carrier_le_lattice_carrier (componentRoot_mem_rootLattice r i j))
    rw [form_componentRoot] at hm
    have hpos : 0 < ((r.componentType i).rationalRootSystem
        (r.valid_componentType i)).root' j (z i) :=
      ((RootPairing.mem_fundamentalAlcove _ _).mp (hz_alc i)).1 j hj
    rw [hm] at hpos ⊢
    have hdq : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd_pos
    have hm_pos : (0 : ℚ) < (m : ℚ) := (div_pos_iff_of_pos_right hdq).mp hpos
    have hm1 : 1 ≤ m := by
      have : 0 < m := by exact_mod_cast hm_pos
      omega
    have hm1q : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm1
    exact div_le_div_of_nonneg_right hm1q (Nat.cast_nonneg d)
  have hθ_le (i : Fin r.components.length) :
      have : Nonempty (Fin (r.componentType i).numRoots) :=
        nonempty_fin_numRoots _ (r.valid_componentType i)
      ((r.componentType i).rationalRootSystem (r.valid_componentType i)).root'
          ((r.componentType i).rationalBase (r.valid_componentType i)).highestRoot (z i) ≤
        ((d : ℚ) - 1) / (d : ℚ) := by
    have : Nonempty (Fin (r.componentType i).numRoots) :=
      nonempty_fin_numRoots _ (r.valid_componentType i)
    let b := (r.componentType i).rationalBase (r.valid_componentType i)
    obtain ⟨m, hm⟩ := hpair_d_int
      (r.rootLattice_carrier_le_lattice_carrier (componentRoot_mem_rootLattice r i b.highestRoot))
    rw [form_componentRoot] at hm
    have hlt : ((r.componentType i).rationalRootSystem
        (r.valid_componentType i)).root' b.highestRoot (z i) < 1 :=
      ((RootPairing.mem_fundamentalAlcove _ _).mp (hz_alc i)).2
    change ((r.componentType i).rationalRootSystem
      (r.valid_componentType i)).root' b.highestRoot (z i) ≤ ((d : ℚ) - 1) / (d : ℚ)
    rw [hm] at hlt ⊢
    have hdq : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd_pos
    have hmd : (m : ℚ) < (d : ℚ) := (div_lt_one hdq).mp hlt
    have hmd' : m ≤ (d : ℤ) - 1 := by
      have : m < (d : ℤ) := by exact_mod_cast hmd
      omega
    have hmdq : (m : ℚ) ≤ (d : ℚ) - 1 := by exact_mod_cast hmd'
    exact div_le_div_of_nonneg_right hmdq hdq.le
  have hsum_marks_le (i : Fin r.components.length) :
      have : Nonempty (Fin (r.componentType i).numRoots) :=
        nonempty_fin_numRoots _ (r.valid_componentType i)
      ((r.coxeterNumber : ℚ) - 1) / (d : ℚ) ≤
        ((r.componentType i).rationalRootSystem (r.valid_componentType i)).root'
          ((r.componentType i).rationalBase (r.valid_componentType i)).highestRoot (z i) := by
    have : Nonempty (Fin (r.componentType i).numRoots) :=
      nonempty_fin_numRoots _ (r.valid_componentType i)
    let P := (r.componentType i).rationalRootSystem (r.valid_componentType i)
    let b := (r.componentType i).rationalBase (r.valid_componentType i)
    have hθ_sum : P.root' b.highestRoot (z i) =
        ∑ j : b.support, (b.affineMarks (some j) : ℚ) * P.root' j (z i) := by
      rw [RootPairing.root', b.root_highestRoot_eq_sum_affineMarks, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
    have hmarks_sum :
        ∑ j : b.support, (b.affineMarks (some j) : ℚ) = (r.coxeterNumber : ℚ) - 1 := by
      have h1 := b.sum_affineMarks
      rw [Fintype.sum_option, RootPairing.Base.affineMarks_none] at h1
      have h2 := height_highestRoot_add_one_eq_coxeterNumber r i
      change b.height b.highestRoot + 1 = (r.coxeterNumber : ℤ) at h2
      have h3 : ∑ j : b.support, b.affineMarks (some j) = (r.coxeterNumber : ℤ) - 1 := by omega
      exact_mod_cast h3
    change ((r.coxeterNumber : ℚ) - 1) / (d : ℚ) ≤ P.root' b.highestRoot (z i)
    rw [hθ_sum, ← hmarks_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hm_pos : (0 : ℚ) ≤ (b.affineMarks (some j) : ℚ) := by
      exact_mod_cast (b.affineMarks_pos (some j)).le
    have hge : 1 / (d : ℚ) ≤ P.root' j (z i) := hsimple_ge i j.2
    have hmul := mul_le_mul_of_nonneg_left hge hm_pos
    simpa [div_eq_mul_inv] using hmul
  have hcox_le_d : r.coxeterNumber ≤ d := by
    have hlen : 0 < r.components.length := by
      by_contra h0
      have hnil : r.components = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hsum := r.sum_rank_components
      rw [hnil] at hsum
      simp at hsum
    let i0 : Fin r.components.length := ⟨0, hlen⟩
    have : Nonempty (Fin (r.componentType i0).numRoots) :=
      nonempty_fin_numRoots _ (r.valid_componentType i0)
    have hle := (hsum_marks_le i0).trans (hθ_le i0)
    have hdq : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd_pos
    have h1 : (r.coxeterNumber : ℚ) - 1 ≤ (d : ℚ) - 1 :=
      (div_le_div_iff_of_pos_right hdq).mp hle
    exact_mod_cast (by linarith : (r.coxeterNumber : ℚ) ≤ (d : ℚ))
  have hnearest_root {x : Fin 24 → ℚ} (hxΛ : x ∈ leechLattice.carrier)
      (hx2 : leechLattice.form (x - w) (x - w) = 2) :
      w - x ∈ N.carrier ∧
      r.lattice.form (g (e (w - x))) (g (e (w - x))) = 2 ∧
      ∃ m : ℤ, r.lattice.form (g (e (w - x))) z = 1 / (d : ℚ) + (m : ℚ) := by
    obtain ⟨kx, hkx⟩ := isEven_leechLattice.exists_norm_eq_two_mul ⟨x, hxΛ⟩
    rw [norm_apply] at hkx
    have hxw_int : ∃ zx : ℤ, (zx : ℚ) = leechLattice.form x w := by
      refine ⟨kx, ?_⟩
      have hexp : leechLattice.form (x - w) (x - w) =
          leechLattice.form x x - 2 * leechLattice.form x w + leechLattice.form w w := by
        simp only [map_sub, LinearMap.sub_apply, leechLattice.isSymm.eq w x]
        ring
      linarith
    have hx_ker : x ∈ kerPairingSubmodule leechLattice w :=
      (mem_kerPairingSubmodule_iff _ _ _).mpr ⟨hxΛ, hxw_int⟩
    have hwx_N : w - x ∈ N.carrier := by
      rw [vectorNeighbor_carrier, vectorNeighborCarrier_def, sub_eq_add_neg]
      exact Submodule.add_mem_sup (neg_mem hx_ker) (Submodule.mem_span_singleton_self w) |>
        fun h ↦ by simpa [add_comm] using h
    have hnorm2 : r.lattice.form (g (e (w - x))) (g (e (w - x))) = 2 := by
      rw [g.map_app, e.map_app, vectorNeighbor_form]
      have hneg : w - x = -(x - w) := by abel
      rw [hneg, map_neg, map_neg, LinearMap.neg_apply, neg_neg, hx2]
    obtain ⟨z1, hz1⟩ := Submodule.mem_one.mp (leechLattice.form_mem_one ⟨x, hxΛ⟩ ⟨u₀, hu₀_mem⟩)
    obtain ⟨z2, hz2⟩ := Submodule.mem_one.mp
      (r.lattice.form_mem_one
        ⟨g (e (w - x)), (g.apply_mem_carrier_iff _).mpr ((e.apply_mem_carrier_iff _).mpr hwx_N)⟩
        ⟨q, r.rootLattice_carrier_le_lattice_carrier hq_mem⟩)
    refine ⟨hwx_N, hnorm2, ku₀ - z1 + z2, ?_⟩
    rw [show r.lattice.form (g (e (w - x))) z =
        r.lattice.form (g (e (w - x))) (g (e u₀)) + r.lattice.form (g (e (w - x))) q from
      map_add _ _ _, g.map_app, e.map_app, vectorNeighbor_form, map_sub, LinearMap.sub_apply,
      leechLattice.isSymm.eq w u₀, hku₀]
    have hz1' : leechLattice.form x u₀ = (z1 : ℚ) := by simpa [eq_intCast] using hz1.symm
    have hz2' : r.lattice.form (g (e (w - x))) q = (z2 : ℚ) := by simpa [eq_intCast] using hz2.symm
    rw [hz1', hz2']
    push_cast
    ring
  have hcomp_s (x : {x // x ∈ s}) :
      ∃ (i : Fin r.components.length) (k : Fin (r.componentType i).numRoots),
        g (e (w - x.1)) = componentRoot r i k := by
    have hx := hs_sub x.1 x.2
    have hnr := hnearest_root hx.1 hx.2
    exact exists_componentRoot_eq_of_norm_two r
      ((g.apply_mem_carrier_iff _).mpr ((e.apply_mem_carrier_iff _).mpr hnr.1)) hnr.2.1
  choose comp_s root_s hge_s using hcomp_s
  obtain ⟨x₀, hx₀⟩ := hs_ne
  let i0 : Fin r.components.length := comp_s ⟨x₀, hx₀⟩
  let P0 := (r.componentType i0).rationalRootSystem (r.valid_componentType i0)
  let b0 := (r.componentType i0).rationalBase (r.valid_componentType i0)
  have : Nonempty (Fin (r.componentType i0).numRoots) :=
    nonempty_fin_numRoots _ (r.valid_componentType i0)
  have hproj0 : ∑ x ∈ s.attach,
      (if comp_s x = i0 then c x.1 • (g (e (w - x.1)) i0) else 0) = 0 := by
    have hsum_ge : ∑ x ∈ s.attach, c x.1 • g (e (w - x.1)) = 0 := by
      have hneg : ∑ x ∈ s, c x • (w - x) = 0 := by
        have h1 : ∑ x ∈ s, c x • (w - x) = -(∑ x ∈ s, c x • (x - w)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← smul_neg, neg_sub]
        rw [h1, hsum0, neg_zero]
      have hmap : g (e (∑ x ∈ s, c x • (w - x))) = 0 := by rw [hneg, map_zero, map_zero]
      rw [map_sum, map_sum] at hmap
      simp only [map_smul] at hmap
      rw [Finset.sum_attach (f := fun x ↦ c x • g (e (w - x)))]
      exact hmap
    have hcoord := congrFun hsum_ge i0
    rw [Finset.sum_apply, Pi.zero_apply] at hcoord
    refine Eq.trans (Finset.sum_congr rfl fun x _ ↦ ?_) hcoord
    by_cases hci : comp_s x = i0
    · simp [hci]
    · simp only [hci, ↓reduceIte, Pi.smul_apply]
      rw [hge_s x, componentRoot_apply_ne r (comp_s x) i0 (root_s x) (Ne.symm hci), smul_zero]
  have hval_i0 (x : {x // x ∈ s}) (hci : comp_s x = i0) :
      let k := castRoot hci (root_s x)
      (b0.IsPos k → P0.root' k (z i0) = 1 / (d : ℚ) ∧ k ∈ b0.support) ∧
      (¬ b0.IsPos k → P0.root' k (z i0) = 1 / (d : ℚ) - 1) := by
    intro k
    have hx := hs_sub x.1 x.2
    obtain ⟨m, hm⟩ := (hnearest_root hx.1 hx.2).2.2
    have hk_eq : g (e (w - x.1)) = componentRoot r i0 k := by
      rw [hge_s x, componentRoot_castRoot hci (root_s x)]
    rw [hk_eq, form_componentRoot] at hm
    have hlt1 : P0.root' k (z i0) < 1 :=
      RootPairing.root'_lt_one_of_mem_fundamentalAlcove (hz_alc i0) k
    have hgt1 : -1 < P0.root' k (z i0) :=
      RootPairing.neg_one_lt_root'_of_mem_fundamentalAlcove (hz_alc i0) k
    have hdq : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd_pos
    have h1d_pos : (0 : ℚ) < 1 / (d : ℚ) := div_pos one_pos hdq
    have h1d_lt1 : 1 / (d : ℚ) < 1 := (div_lt_one hdq).mpr (by exact_mod_cast (by omega : 1 < d))
    constructor
    · intro hpos
      have hgt0 : 0 < P0.root' k (z i0) :=
        ((RootPairing.mem_fundamentalAlcove_iff_forall_isPos).mp (hz_alc i0) k hpos).1
      have hm0 : m = 0 := by
        have hlt_q : (m : ℚ) < 1 := by linarith
        have hgt_q : (-1 : ℚ) < (m : ℚ) := by linarith
        have h1 : m < 1 := by exact_mod_cast hlt_q
        have h2 : -1 < m := by exact_mod_cast hgt_q
        omega
      have hval : P0.root' k (z i0) = 1 / (d : ℚ) := by
        change P0.root' k (z i0) = 1 / (d : ℚ) + (m : ℚ) at hm
        rw [hm, hm0, Int.cast_zero, add_zero]
      obtain ⟨f_c, -, hf_eq⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P0 b0
        ((TauCeti.mem_posRoots P0 b0 k).mpr hpos)
      have hf_eq_z : P0.root k = ∑ j ∈ b0.support, (f_c j : ℤ) • P0.root j := by
        rw [hf_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [natCast_zsmul]
      have hheight_le : (b0.height k : ℚ) / (d : ℚ) ≤ P0.root' k (z i0) := by
        rw [b0.height_eq_sum hf_eq_z]
        have hpair_sum : P0.root' k (z i0) =
            ∑ j ∈ b0.support, (f_c j : ℚ) * P0.root' j (z i0) := by
          rw [RootPairing.root', hf_eq, map_sum, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
        rw [hpair_sum, Int.cast_sum, Finset.sum_div]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hfc : (0 : ℚ) ≤ (f_c j : ℚ) := Nat.cast_nonneg (f_c j)
        have hge : 1 / (d : ℚ) ≤ P0.root' j (z i0) := hsimple_ge i0 hj
        have hmul := mul_le_mul_of_nonneg_left hge hfc
        simpa [div_eq_mul_inv] using hmul
      have hht1 : b0.height k = 1 := by
        have hpos_ht : 0 < b0.height k := b0.isPos_iff.mp hpos
        have hle_q : (b0.height k : ℚ) ≤ 1 := by
          rw [hval] at hheight_le
          exact (div_le_div_iff_of_pos_right hdq).mp hheight_le
        have hle_z : b0.height k ≤ 1 := by exact_mod_cast hle_q
        omega
      exact ⟨hval, b0.height_eq_one_iff.mp hht1⟩
    · intro hneg
      have hlt0 : P0.root' k (z i0) < 0 :=
        RootPairing.root'_neg_of_not_isPos
          ((RootPairing.mem_fundamentalAlcove _ _).mp (hz_alc i0)).1 hneg
      have hm1 : m = -1 := by
        have hlt_q : (m : ℚ) < 0 := by linarith
        have hgt_q : (-2 : ℚ) < (m : ℚ) := by linarith
        have h1 : m < 0 := by exact_mod_cast hlt_q
        have h2 : -2 < m := by exact_mod_cast hgt_q
        omega
      change P0.root' k (z i0) = 1 / (d : ℚ) + (m : ℚ) at hm
      rw [hm, hm1]
      push_cast
      ring
  have hex_neg : ∃ y ∈ s.attach, ∃ hci : comp_s y = i0, ¬ b0.IsPos (castRoot hci (root_s y)) := by
    by_contra hno
    push Not at hno
    have hpair0 : ((r.componentType i0).rootLattice (r.isSimplyLaced_componentType i0)).form
        (∑ x ∈ s.attach, if comp_s x = i0 then c x.1 • (g (e (w - x.1)) i0) else 0) (z i0) = 0 := by
      rw [hproj0, map_zero, LinearMap.zero_apply]
    rw [map_sum, LinearMap.sum_apply] at hpair0
    have hpos_sum : 0 < ∑ x ∈ s.attach,
        ((r.componentType i0).rootLattice (r.isSimplyLaced_componentType i0)).form
          (if comp_s x = i0 then c x.1 • (g (e (w - x.1)) i0) else 0) (z i0) := by
      refine Finset.sum_pos' (fun x _ ↦ ?_) ⟨⟨x₀, hx₀⟩, Finset.mem_attach _ _, ?_⟩
      · by_cases hci : comp_s x = i0
        · simp only [hci, ↓reduceIte, map_smul, LinearMap.smul_apply, smul_eq_mul]
          have hkx : g (e (w - x.1)) i0 = P0.coroot (castRoot hci (root_s x)) := by
            rw [hge_s x, ← componentRoot_castRoot hci (root_s x), componentRoot_apply_self,
              coroot_rationalRootSystem_eq_rootLatticeRoot]
          rw [hkx, ← root'_rationalRootSystem_eq_form_coroot]
          rw [(hval_i0 x hci).1 (hno x (Finset.mem_attach _ _) hci) |>.1]
          exact mul_nonneg (hc_pos x.1 x.2).le (div_nonneg zero_le_one (Nat.cast_nonneg d))
        · simp [hci]
      · have hci : comp_s ⟨x₀, hx₀⟩ = i0 := rfl
        simp only [hci, ↓reduceIte, map_smul, LinearMap.smul_apply, smul_eq_mul]
        have hkx : g (e (w - x₀)) i0 = P0.coroot (castRoot hci (root_s ⟨x₀, hx₀⟩)) := by
          rw [hge_s ⟨x₀, hx₀⟩, ← componentRoot_castRoot hci (root_s ⟨x₀, hx₀⟩),
            componentRoot_apply_self, coroot_rationalRootSystem_eq_rootLatticeRoot]
        rw [hkx, ← root'_rationalRootSystem_eq_form_coroot]
        rw [(hval_i0 ⟨x₀, hx₀⟩ hci).1 (hno ⟨x₀, hx₀⟩ (Finset.mem_attach _ _) hci) |>.1]
        exact mul_pos (hc_pos x₀ hx₀) (div_pos one_pos (Nat.cast_pos.mpr hd_pos))
    linarith
  obtain ⟨y, _, hy_ci, hy_neg⟩ := hex_neg
  let ky : Fin (r.componentType i0).numRoots := castRoot hy_ci (root_s y)
  let ky' : Fin (r.componentType i0).numRoots := P0.reflectionPerm ky ky
  have hky'_pos : b0.IsPos ky' := by
    by_contra hnot
    have h1 := RootPairing.root'_neg_of_not_isPos
      ((RootPairing.mem_fundamentalAlcove _ _).mp (hz_alc i0)).1 hy_neg
    have h2 := RootPairing.root'_neg_of_not_isPos
      ((RootPairing.mem_fundamentalAlcove _ _).mp (hz_alc i0)).1 hnot
    have h3 : P0.root' ky' (z i0) = -P0.root' ky (z i0) := by
      simp [ky', RootPairing.root'_reflectionPerm_self]
    linarith
  have hcoroot_nonneg_of_isPos (k : Fin (r.componentType i0).numRoots) (hk : b0.IsPos k)
      (j : Fin (r.componentType i0).rank) : 0 ≤ P0.coroot k j := by
    obtain ⟨fc, -, hfc_eq⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P0.flip b0.flip
      ((TauCeti.mem_posRoots P0.flip b0.flip k).mpr
        ((RootPairing.Base.isPos_flip_iff P0 b0 k).mpr hk))
    change 0 ≤ P0.flip.root k j
    rw [hfc_eq, Finset.sum_apply]
    refine Finset.sum_nonneg fun s' hs' ↦ ?_
    rw [Pi.smul_apply, nsmul_eq_mul]
    have hs'_supp : s' ∈ b0.support := hs'
    let idx := ((r.componentType i0).simpleSupportEquiv (r.valid_componentType i0)).symm
      ⟨s', hs'_supp⟩
    have hs'_eq : s' = (r.componentType i0).simpleIndex (r.valid_componentType i0) idx := by
      have h1 := ((r.componentType i0).simpleSupportEquiv
        (r.valid_componentType i0)).apply_symm_apply ⟨s', hs'_supp⟩
      have h2 := congrArg Subtype.val h1
      rw [DynkinType.coe_simpleSupportEquiv] at h2
      exact h2.symm
    have hfc_nn : (0 : ℚ) ≤ (fc s' : ℚ) := Nat.cast_nonneg (fc s')
    refine mul_nonneg hfc_nn ?_
    change 0 ≤ P0.coroot s' j
    rw [hs'_eq, DynkinType.coroot_rationalRootSystem_simpleIndex, Pi.single_apply]
    split_ifs <;> norm_num
  have hcoord_val (j : Fin (r.componentType i0).rank)
      (hj : 0 < ((r.componentType i0).simplyConnectedRootDatum (r.valid_componentType i0)).coroot
        ky' j) :
      P0.root' ((r.componentType i0).simpleIndex (r.valid_componentType i0) j) (z i0) =
        1 / (d : ℚ) := by
    have hsum_j := congrFun hproj0 j
    rw [Finset.sum_apply, Pi.zero_apply] at hsum_j
    have hy_term : (if comp_s y = i0 then c y.1 • (g (e (w - y.1)) i0) else 0) j < 0 := by
      simp only [hy_ci, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
      have hgy : g (e (w - y.1)) i0 = P0.coroot ky := by
        rw [hge_s y, ← componentRoot_castRoot hy_ci (root_s y), componentRoot_apply_self,
          coroot_rationalRootSystem_eq_rootLatticeRoot]
      have hneg_c : P0.coroot ky j =
          -((((r.componentType i0).simplyConnectedRootDatum
            (r.valid_componentType i0)).coroot ky' j : ℤ) : ℚ) := by
        have h1 : P0.coroot ky' = -P0.coroot ky := by
          simp [ky', RootPairing.coroot_reflectionPerm]
        have h2 := congrFun h1 j
        rw [Pi.neg_apply, DynkinType.coroot_rationalRootSystem] at h2
        linarith
      rw [hgy, hneg_c]
      have hjq : (0 : ℚ) < (((r.componentType i0).simplyConnectedRootDatum
          (r.valid_componentType i0)).coroot ky' j : ℚ) := by
        exact_mod_cast hj
      nlinarith [hc_pos y.1 y.2]
    have hex_pos_term : ∃ x ∈ s.attach,
        0 < (if comp_s x = i0 then c x.1 • (g (e (w - x.1)) i0) else 0) j := by
      by_contra hle
      push Not at hle
      have hlt0 : ∑ x ∈ s.attach,
          (if comp_s x = i0 then c x.1 • (g (e (w - x.1)) i0) else 0) j < 0 :=
        Finset.sum_neg' (fun x hx ↦ hle x hx) ⟨y, Finset.mem_attach _ _, hy_term⟩
      linarith
    obtain ⟨x, _, hx_pos_j⟩ := hex_pos_term
    by_cases hci : comp_s x = i0
    · simp only [hci, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at hx_pos_j
      let kx : Fin (r.componentType i0).numRoots := castRoot hci (root_s x)
      have hgx : g (e (w - x.1)) i0 = P0.coroot kx := by
        rw [hge_s x, ← componentRoot_castRoot hci (root_s x), componentRoot_apply_self,
          coroot_rationalRootSystem_eq_rootLatticeRoot]
      rw [hgx] at hx_pos_j
      have hkx_j_pos : 0 < P0.coroot kx j := by
        have hc := hc_pos x.1 x.2
        nlinarith
      have hkx_pos : b0.IsPos kx := by
        by_contra hkx_neg
        have hkx_opp : b0.IsPos (P0.reflectionPerm kx kx) := by
          by_contra hnot
          have h1 := RootPairing.root'_neg_of_not_isPos
            ((RootPairing.mem_fundamentalAlcove _ _).mp (hz_alc i0)).1 hkx_neg
          have h2 := RootPairing.root'_neg_of_not_isPos
            ((RootPairing.mem_fundamentalAlcove _ _).mp (hz_alc i0)).1 hnot
          have h3 : P0.root' (P0.reflectionPerm kx kx) (z i0) = -P0.root' kx (z i0) := by
            simp [RootPairing.root'_reflectionPerm_self]
          linarith
        have hopp_j : 0 ≤ P0.coroot (P0.reflectionPerm kx kx) j :=
          hcoroot_nonneg_of_isPos _ hkx_opp j
        have hneg_c : P0.coroot (P0.reflectionPerm kx kx) j = -P0.coroot kx j := by
          simp [RootPairing.coroot_reflectionPerm]
        linarith
      obtain ⟨hval_kx, hkx_supp⟩ := (hval_i0 x hci).1 hkx_pos
      let idx := ((r.componentType i0).simpleSupportEquiv (r.valid_componentType i0)).symm
        ⟨kx, hkx_supp⟩
      have hkx_eq : kx = (r.componentType i0).simpleIndex (r.valid_componentType i0) idx := by
        have h1 := ((r.componentType i0).simpleSupportEquiv
          (r.valid_componentType i0)).apply_symm_apply ⟨kx, hkx_supp⟩
        have h2 := congrArg Subtype.val h1
        rw [DynkinType.coe_simpleSupportEquiv] at h2
        exact h2.symm
      rw [hkx_eq, DynkinType.coroot_rationalRootSystem_simpleIndex, Pi.single_apply] at hkx_j_pos
      have hidx_j : idx = j := by
        by_contra hne
        simp [Ne.symm hne] at hkx_j_pos
      rw [← hidx_j, ← hkx_eq]
      exact hval_kx
    · simp [hci] at hx_pos_j
  have hd_le_cox : d ≤ r.coxeterNumber := by
    have hky'_val : P0.root' ky' (z i0) = ((d : ℚ) - 1) / (d : ℚ) := by
      have hneg : P0.root' ky' (z i0) = -P0.root' ky (z i0) := by
        simp [ky', RootPairing.root'_reflectionPerm_self]
      rw [hneg, (hval_i0 y hy_ci).2 hy_neg]
      field_simp [hd0]
      ring
    have hky'_nn (j : Fin (r.componentType i0).rank) :
        0 ≤ ((r.componentType i0).simplyConnectedRootDatum (r.valid_componentType i0)).coroot
          ky' j := by
      have hq : 0 ≤ P0.coroot ky' j := hcoroot_nonneg_of_isPos ky' hky'_pos j
      rw [DynkinType.coroot_rationalRootSystem] at hq
      exact_mod_cast hq
    have hky'_rat : P0.root ky' = ∑ j : Fin (r.componentType i0).rank,
        ((r.componentType i0).simplyConnectedRootDatum (r.valid_componentType i0)).coroot ky' j •
          P0.root ((r.componentType i0).simpleIndex (r.valid_componentType i0) j) := by
      have h1 := (r.componentType i0).root_eq_sum_coroot_smul_root_simpleIndex
        (r.valid_componentType i0) (r.isSimplyLaced_componentType i0) ky'
      ext m
      have hm := congrFun h1 m
      have hq := congrArg (fun z : ℤ ↦ (z : ℚ)) hm
      simp only [Finset.sum_apply, zsmul_eq_mul, Int.cast_sum] at hq
      rw [Finset.sum_apply, DynkinType.root_rationalRootSystem, hq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [P0, DynkinType.root_rationalRootSystem]
    have hky'_expand : P0.root' ky' (z i0) =
        ∑ j : Fin (r.componentType i0).rank,
          (((r.componentType i0).simplyConnectedRootDatum
            (r.valid_componentType i0)).coroot ky' j : ℚ) *
            P0.root' ((r.componentType i0).simpleIndex (r.valid_componentType i0) j) (z i0) := by
      rw [RootPairing.root', hky'_rat, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
    have hky'_sum : P0.root' ky' (z i0) = (b0.height ky' : ℚ) / (d : ℚ) := by
      rw [hky'_expand]
      have hht_eq : b0.height ky' = ∑ j : Fin (r.componentType i0).rank,
          ((r.componentType i0).simplyConnectedRootDatum (r.valid_componentType i0)).coroot
            ky' j := by
        have hsum_r : P0.root ky' = ∑ s' ∈ b0.support,
            (if h : s' ∈ b0.support then
              ((r.componentType i0).simplyConnectedRootDatum (r.valid_componentType i0)).coroot ky'
                (((r.componentType i0).simpleSupportEquiv (r.valid_componentType i0)).symm ⟨s', h⟩)
            else 0) • P0.root s' := by
          rw [hky'_rat, ← Finset.sum_coe_sort b0.support]
          refine Fintype.sum_equiv
            ((r.componentType i0).simpleSupportEquiv (r.valid_componentType i0)) _ _ fun j ↦ ?_
          have hj : (((r.componentType i0).simpleSupportEquiv (r.valid_componentType i0)) j :
              Fin (r.componentType i0).numRoots) =
              (r.componentType i0).simpleIndex (r.valid_componentType i0) j :=
            DynkinType.coe_simpleSupportEquiv _ _ j
          have hmem : (((r.componentType i0).simpleSupportEquiv (r.valid_componentType i0)) j :
              Fin (r.componentType i0).numRoots) ∈ b0.support :=
            (((r.componentType i0).simpleSupportEquiv (r.valid_componentType i0)) j).property
          simp only [hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
          rw [hj]
        rw [b0.height_eq_sum hsum_r, ← Finset.sum_coe_sort b0.support]
        refine (Fintype.sum_equiv
          ((r.componentType i0).simpleSupportEquiv (r.valid_componentType i0)) _ _ fun j ↦ ?_).symm
        have hmem : (((r.componentType i0).simpleSupportEquiv (r.valid_componentType i0)) j :
            Fin (r.componentType i0).numRoots) ∈ b0.support :=
          (((r.componentType i0).simpleSupportEquiv (r.valid_componentType i0)) j).property
        simp only [hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
      rw [hht_eq, Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases (hky'_nn j).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · rw [hcoord_val j hpos]; ring
    have hht_le : b0.height ky' ≤ b0.height b0.highestRoot :=
      b0.height_le_height_highestRoot ky'
    have hht_cox : b0.height b0.highestRoot = (r.coxeterNumber : ℤ) - 1 := by
      have h2 := height_highestRoot_add_one_eq_coxeterNumber r i0
      change b0.height b0.highestRoot + 1 = (r.coxeterNumber : ℤ) at h2
      omega
    have hle_q : ((d : ℚ) - 1) / (d : ℚ) ≤ ((r.coxeterNumber : ℚ) - 1) / (d : ℚ) := by
      rw [← hky'_val, hky'_sum]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg d)
      exact_mod_cast (hht_le.trans (le_of_eq hht_cox))
    have hdq : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd_pos
    have h1 : (d : ℚ) - 1 ≤ (r.coxeterNumber : ℚ) - 1 :=
      (div_le_div_iff_of_pos_right hdq).mp hle_q
    exact_mod_cast (by linarith : (d : ℚ) ≤ (r.coxeterNumber : ℚ))
  have hd_eq : d = r.coxeterNumber := Nat.le_antisymm hd_le_cox hcox_le_d
  have hz_eq_center : z = alcoveCenter r := by
    refine eq_alcoveCenter_of_root'_simple_eq r z fun i s' hs' ↦ ?_
    have : Nonempty (Fin (r.componentType i).numRoots) :=
      nonempty_fin_numRoots _ (r.valid_componentType i)
    let Pi := (r.componentType i).rationalRootSystem (r.valid_componentType i)
    let bi := (r.componentType i).rationalBase (r.valid_componentType i)
    have hθ_sum : Pi.root' bi.highestRoot (z i) =
        ∑ j : bi.support, (bi.affineMarks (some j) : ℚ) * Pi.root' j (z i) := by
      rw [RootPairing.root', bi.root_highestRoot_eq_sum_affineMarks, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
    have hmarks_sum :
        ∑ j : bi.support, (bi.affineMarks (some j) : ℚ) = (r.coxeterNumber : ℚ) - 1 := by
      have h1 := bi.sum_affineMarks
      rw [Fintype.sum_option, RootPairing.Base.affineMarks_none] at h1
      have h2 := height_highestRoot_add_one_eq_coxeterNumber r i
      change bi.height bi.highestRoot + 1 = (r.coxeterNumber : ℤ) at h2
      have h3 : ∑ j : bi.support, bi.affineMarks (some j) = (r.coxeterNumber : ℤ) - 1 := by omega
      exact_mod_cast h3
    have hdiff_sum : ∑ j : bi.support,
        (bi.affineMarks (some j) : ℚ) * (Pi.root' j (z i) - 1 / (r.coxeterNumber : ℚ)) = 0 := by
      have hle_top := hθ_le i
      rw [hd_eq] at hle_top
      have hge_bot := hsum_marks_le i
      rw [hd_eq] at hge_bot
      have hθ_eq : Pi.root' bi.highestRoot (z i) =
          ((r.coxeterNumber : ℚ) - 1) / (r.coxeterNumber : ℚ) := le_antisymm hle_top hge_bot
      have h1 : ∑ j : bi.support,
          (bi.affineMarks (some j) : ℚ) * (Pi.root' j (z i) - 1 / (r.coxeterNumber : ℚ)) =
          (∑ j : bi.support, (bi.affineMarks (some j) : ℚ) * Pi.root' j (z i)) -
          (∑ j : bi.support, (bi.affineMarks (some j) : ℚ)) * (1 / (r.coxeterNumber : ℚ)) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, ← hθ_sum, hθ_eq, hmarks_sum]
      ring
    have hterm_nn (j : bi.support) :
        0 ≤ (bi.affineMarks (some j) : ℚ) * (Pi.root' j (z i) - 1 / (r.coxeterNumber : ℚ)) := by
      refine mul_nonneg (by exact_mod_cast (bi.affineMarks_pos (some j)).le) ?_
      have hge := hsimple_ge i j.2
      rw [hd_eq] at hge
      linarith
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn j).mp hdiff_sum
      ⟨s', hs'⟩ (Finset.mem_univ _)
    have hm_pos : (bi.affineMarks (some ⟨s', hs'⟩) : ℚ) ≠ 0 := by
      have := bi.affineMarks_pos (some ⟨s', hs'⟩)
      exact_mod_cast this.ne'
    have hsub0 : Pi.root' s' (z i) - 1 / (r.coxeterNumber : ℚ) = 0 :=
      (mul_eq_zero.mp hterm0).resolve_left hm_pos
    linarith
  have hord : ∀ m : ℕ, 0 < m → (m • w ∈ leechLattice.carrier ↔ r.coxeterNumber ∣ m) := by
    intro m hm
    rw [← hd_eq]
    have h1 : (m : ℤ) • w ∈ leechLattice.carrier ↔ (d : ℤ) ∣ (m : ℤ) := by
      refine ⟨fun hm_mem ↦ ?_, fun ⟨q', hq'⟩ ↦ ?_⟩
      · have hrem : ((m : ℤ) % (d : ℤ)) • w ∈ leechLattice.carrier := by
          rw [show (m : ℤ) % (d : ℤ) = (m : ℤ) - (d : ℤ) * ((m : ℤ) / (d : ℤ)) by
            linarith [Int.mul_ediv_add_emod (m : ℤ) d], sub_smul, mul_comm, mul_smul]
          exact sub_mem hm_mem (Submodule.smul_mem _ _ hd_mem)
        have h0 : 0 ≤ (m : ℤ) % (d : ℤ) := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hd_pos.ne')
        have hlt : (m : ℤ) % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hd_pos)
        by_contra hndvd
        have hne0 : (m : ℤ) % (d : ℤ) ≠ 0 := fun h ↦ hndvd (Int.dvd_of_emod_eq_zero h)
        exact hd_min ((m : ℤ) % (d : ℤ)).toNat (by omega) (by omega)
          ((Int.toNat_of_nonneg h0).symm ▸ hrem)
      · rw [hq', mul_comm, mul_smul]
        exact Submodule.smul_mem _ q' hd_mem
    simpa [natCast_zsmul, Int.natCast_dvd_natCast] using h1
  refine ⟨hord, u₀, g, q, hu₀_mem, ⟨ku₀, hd_eq ▸ hku₀⟩, hΛeq, hkerN, hq_mem, hz_eq_center, ?_⟩
  intro x
  constructor
  · intro ⟨hxΛ, hx2⟩
    have hnr := hnearest_root hxΛ hx2
    obtain ⟨i, k, hk⟩ := exists_componentRoot_eq_of_norm_two r
      ((g.apply_mem_carrier_iff _).mpr ((e.apply_mem_carrier_iff _).mpr hnr.1)) hnr.2.1
    have : Nonempty (Fin (r.componentType i).numRoots) :=
      nonempty_fin_numRoots _ (r.valid_componentType i)
    let bi := (r.componentType i).rationalBase (r.valid_componentType i)
    let Pi := (r.componentType i).rationalRootSystem (r.valid_componentType i)
    obtain ⟨m, hm⟩ := hnr.2.2
    rw [hk, hz_eq_center, form_componentRoot, root'_alcoveCenter, hd_eq] at hm
    have hcox_pos : (0 : ℚ) < (r.coxeterNumber : ℚ) := by
      have : 0 < r.coxeterNumber := by omega
      exact_mod_cast this
    have hht_eq : bi.height k = 1 + m * (r.coxeterNumber : ℤ) := by
      have hmul : (bi.height k : ℚ) = 1 + (m : ℚ) * (r.coxeterNumber : ℚ) := by
        field_simp [hcox_pos.ne'] at hm
        linarith
      exact_mod_cast hmul
    have hhi := bi.height_le_height_highestRoot k
    have hlo := bi.neg_height_highestRoot_le_height k
    have hcox_ht := height_highestRoot_add_one_eq_coxeterNumber r i
    change bi.height bi.highestRoot + 1 = (r.coxeterNumber : ℤ) at hcox_ht
    have hm_cases : m = 0 ∨ m = -1 := by
      have h1 : m * (r.coxeterNumber : ℤ) ≤ (r.coxeterNumber : ℤ) - 2 := by omega
      have h2 : -(r.coxeterNumber : ℤ) ≤ m * (r.coxeterNumber : ℤ) := by omega
      have h3 : (2 : ℤ) ≤ (r.coxeterNumber : ℤ) := by omega
      rcases lt_trichotomy m 0 with hlt | rfl | hgt
      · right
        nlinarith
      · left; rfl
      · exfalso
        nlinarith
    rcases hm_cases with rfl | rfl
    · have hk1 : bi.height k = 1 := by omega
      have hks : k ∈ bi.support := bi.height_eq_one_iff.mp hk1
      refine ⟨i, some ⟨k, hks⟩, ?_⟩
      simpa only [RootPairing.Base.affineSimpleRootIndex_some] using hk
    · have hk_neg : bi.height k = -bi.height bi.highestRoot := by omega
      have hk_eq : k = Pi.reflectionPerm bi.highestRoot bi.highestRoot := by
        by_contra hne
        have := bi.neg_height_highestRoot_lt_height hne
        omega
      refine ⟨i, none, ?_⟩
      dsimp only
      rw [RootPairing.Base.affineSimpleRootIndex_none]
      change g (e (w - x)) = componentRoot r i (Pi.reflectionPerm bi.highestRoot bi.highestRoot)
      rw [← hk_eq]
      exact hk
  · rintro ⟨i, a, hge_eq⟩
    have : Nonempty (Fin (r.componentType i).numRoots) :=
      nonempty_fin_numRoots _ (r.valid_componentType i)
    let bi := (r.componentType i).rationalBase (r.valid_componentType i)
    let α := componentRoot r i (bi.affineSimpleRootIndex a)
    have hwx_eq : w - x = e.symm (g.symm α) := by
      have h1 := congrArg (fun v ↦ e.symm (g.symm v)) hge_eq
      simpa [α] using h1
    have hαN : e.symm (g.symm α) ∈ N.carrier :=
      (e.symm.apply_mem_carrier_iff _).mpr ((g.symm.apply_mem_carrier_iff _).mpr
        (r.rootLattice_carrier_le_lattice_carrier (componentRoot_mem_rootLattice r i _)))
    have hxN : x ∈ N.carrier := by
      have hx_eq : x = w - e.symm (g.symm α) := by
        have h1 := congrArg (fun v ↦ w - v) hwx_eq
        simpa using h1
      have hwN : w ∈ N.carrier := by
        rw [vectorNeighbor_carrier, vectorNeighborCarrier_def]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
      rw [hx_eq]
      exact sub_mem hwN hαN
    have hα_z : ∃ m : ℤ, r.lattice.form α z = 1 / (r.coxeterNumber : ℚ) + (m : ℚ) := by
      rw [hz_eq_center, form_componentRoot, root'_alcoveCenter]
      cases a with
      | none =>
        refine ⟨-1, ?_⟩
        have h1 : bi.height (bi.affineSimpleRootIndex none) = -bi.height bi.highestRoot := by
          rw [RootPairing.Base.affineSimpleRootIndex_none]
          exact bi.height_reflectionPerm_self bi.highestRoot
        have h2 := height_highestRoot_add_one_eq_coxeterNumber r i
        change bi.height bi.highestRoot + 1 = (r.coxeterNumber : ℤ) at h2
        have h3 : (bi.height (bi.affineSimpleRootIndex none) : ℚ) = 1 - (r.coxeterNumber : ℚ) := by
          have : bi.height (bi.affineSimpleRootIndex none) = 1 - (r.coxeterNumber : ℤ) := by omega
          exact_mod_cast this
        rw [h3]
        have hcox0 : (r.coxeterNumber : ℚ) ≠ 0 := by
          have : 0 < r.coxeterNumber := by omega
          exact_mod_cast this.ne'
        field_simp [hcox0]
        ring
      | some j =>
        refine ⟨0, ?_⟩
        have h1 : bi.height (bi.affineSimpleRootIndex (some j)) = 1 := by
          rw [RootPairing.Base.affineSimpleRootIndex_some]
          exact bi.height_one_of_mem_support j.2
        rw [h1]
        simp
    obtain ⟨mα, hmα⟩ := hα_z
    obtain ⟨zq, hzq⟩ := Submodule.mem_one.mp
      (r.lattice.form_mem_one
        ⟨α, r.rootLattice_carrier_le_lattice_carrier (componentRoot_mem_rootLattice r i _)⟩
        ⟨q, r.rootLattice_carrier_le_lattice_carrier hq_mem⟩)
    have hα_u₀ : leechLattice.form (e.symm (g.symm α)) u₀ =
        1 / (r.coxeterNumber : ℚ) + ((mα - zq : ℤ) : ℚ) := by
      have h1 : leechLattice.form (e.symm (g.symm α)) u₀ = r.lattice.form α (g (e u₀)) := by
        have ha1 := g.map_app (g.symm α) (e u₀)
        rw [g.apply_symm_apply] at ha1
        have ha2 := e.map_app (e.symm (g.symm α)) u₀
        rw [e.apply_symm_apply, vectorNeighbor_form] at ha2
        exact ha2.symm.trans ha1.symm
      rw [h1]
      have h2 : r.lattice.form α z = r.lattice.form α (g (e u₀)) + r.lattice.form α q :=
        map_add _ _ _
      have hzq' : r.lattice.form α q = (zq : ℚ) := by simpa [eq_intCast] using hzq.symm
      push_cast
      linarith
    have hx_ker : x ∈ kerPairingSubmodule N u₀ := by
      rw [mem_kerPairingSubmodule_iff]
      refine ⟨hxN, ku₀ - (mα - zq), ?_⟩
      rw [vectorNeighbor_form]
      have hx_eq : x = w - e.symm (g.symm α) := by
        have h1 := congrArg (fun v ↦ w - v) hwx_eq
        simpa using h1
      rw [hx_eq, map_sub, LinearMap.sub_apply, leechLattice.isSymm.eq w u₀, hku₀, hd_eq, hα_u₀]
      push_cast
      ring
    rw [hkerN, mem_kerPairingSubmodule_iff] at hx_ker
    refine ⟨hx_ker.1, ?_⟩
    have hsub : x - w = -(w - x) := by abel
    rw [hsub, map_neg, map_neg, LinearMap.neg_apply, neg_neg, hwx_eq]
    have h1 := e.symm.map_app (g.symm α) (g.symm α)
    rw [vectorNeighbor_form] at h1
    exact h1.trans ((g.symm.map_app α α).trans (form_componentRoot_self r i _))

/-! ## Public theorems exported by `AlcoveRigidity` -/

/-- **Alcove rigidity for norm-`2` Leech deep holes**: if `w` is a norm-`2` vector of
`Fin 24 → ℚ` admitting a positive convex combination of nearest lattice vectors in
`TauCeti.leechLattice`, and `e : Isometry Λ^{[w]} r.lattice`, then:
1. the exact order of `w` modulo `Λ` is `r.coxeterNumber`;
2. `S(w)` is a finite set `T` of cardinality `24 + r.components.length` carrying strictly positive
   weights `μ x > 0` with `∑ x ∈ T, μ x • (x - w) = 0`;
3. `S(w) - w` spans `Fin 24 → ℚ`. -/
theorem alcoveRigidity_of_convexRelation {w : Fin 24 → ℚ}
    (hw : leechLattice.form w w = 2)
    (r : RootfulNiemeierType)
    (e : Isometry (vectorNeighbor leechLattice w ⟨2, by exact_mod_cast hw.symm⟩) r.lattice)
    (s : Finset (Fin 24 → ℚ)) (c : (Fin 24 → ℚ) → ℚ)
    (hs_ne : s.Nonempty)
    (hs_sub : ∀ x ∈ s, x ∈ leechLattice.carrier ∧ leechLattice.form (x - w) (x - w) = 2)
    (hc_pos : ∀ x ∈ s, 0 < c x)
    (hsum0 : ∑ x ∈ s, c x • (x - w) = 0) :
    (∀ m : ℕ, 0 < m → (m • w ∈ leechLattice.carrier ↔ r.coxeterNumber ∣ m)) ∧
    ∃ (T : Finset (Fin 24 → ℚ)) (μ : (Fin 24 → ℚ) → ℚ),
      (∀ x, x ∈ T ↔ x ∈ nearestVectors w) ∧
      T.card = 24 + r.components.length ∧
      (∀ x ∈ T, 0 < μ x) ∧
      ∑ x ∈ T, μ x • (x - w) = 0 ∧
      Submodule.span ℚ ((fun x ↦ x - w) '' (T : Set (Fin 24 → ℚ))) = ⊤ := by
  classical
  obtain ⟨hord, u₀, g, q, _, _, _, _, _, _, hchar⟩ :=
    alcoveRigidity_core hw r e s c hs_ne hs_sub hc_pos hsum0
  let ι := Σ i : Fin r.components.length,
    Option ((r.componentType i).rationalBase (r.valid_componentType i)).support
  let φ : ι → Fin 24 → ℚ := fun ⟨i, a⟩ ↦
    have : Nonempty (Fin (r.componentType i).numRoots) :=
      nonempty_fin_numRoots _ (r.valid_componentType i)
    w - e.symm (g.symm (componentRoot r i
      (((r.componentType i).rationalBase (r.valid_componentType i)).affineSimpleRootIndex a)))
  have hφ_inj : Function.Injective φ := by
    rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ heq
    have : Nonempty (Fin (r.componentType i₁).numRoots) :=
      nonempty_fin_numRoots _ (r.valid_componentType i₁)
    have : Nonempty (Fin (r.componentType i₂).numRoots) :=
      nonempty_fin_numRoots _ (r.valid_componentType i₂)
    have hcomp_eq : componentRoot r i₁
        (((r.componentType i₁).rationalBase (r.valid_componentType i₁)).affineSimpleRootIndex
          a₁) =
        componentRoot r i₂
        (((r.componentType i₂).rationalBase (r.valid_componentType i₂)).affineSimpleRootIndex
          a₂) := by
      have h1 : e.symm (g.symm (componentRoot r i₁
          (((r.componentType i₁).rationalBase (r.valid_componentType i₁)).affineSimpleRootIndex
            a₁))) =
          e.symm (g.symm (componentRoot r i₂
          (((r.componentType i₂).rationalBase (r.valid_componentType i₂)).affineSimpleRootIndex
            a₂))) := by
        have hsub := congrArg (fun v ↦ w - v) heq
        simpa [φ] using hsub
      exact g.symm.injective (e.symm.injective h1)
    have hi : i₁ = i₂ := by
      by_contra hne
      have h0 := congrFun hcomp_eq i₁
      rw [componentRoot_apply_self, componentRoot_apply_ne r i₂ i₁ _ hne] at h0
      have hnorm := ((r.componentType i₁).norm_rootLatticeRoot (r.isSimplyLaced_componentType i₁)
        (r.valid_componentType i₁)
        (((r.componentType i₁).rationalBase (r.valid_componentType i₁)).affineSimpleRootIndex a₁))
      rw [norm_apply, h0, map_zero] at hnorm
      norm_num at hnorm
    subst hi
    have hroot_eq : ((r.componentType i₁).rootLatticeRoot (r.isSimplyLaced_componentType i₁)
        (r.valid_componentType i₁)
        (((r.componentType i₁).rationalBase (r.valid_componentType i₁)).affineSimpleRootIndex
          a₁)) =
        ((r.componentType i₁).rootLatticeRoot (r.isSimplyLaced_componentType i₁)
        (r.valid_componentType i₁)
        (((r.componentType i₁).rationalBase (r.valid_componentType i₁)).affineSimpleRootIndex
          a₂)) := by
      apply Subtype.ext
      have h1 := congrFun hcomp_eq i₁
      simpa [componentRoot_apply_self] using h1
    have hind_eq := DynkinType.rootLatticeRoot_injective _ _ _ hroot_eq
    have ha : a₁ = a₂ := by
      let Pi := (r.componentType i₁).rationalRootSystem (r.valid_componentType i₁)
      let bi := (r.componentType i₁).rationalBase (r.valid_componentType i₁)
      have hneg : bi.height (Pi.reflectionPerm bi.highestRoot bi.highestRoot) =
          -bi.height bi.highestRoot := bi.height_reflectionPerm_self bi.highestRoot
      cases a₁ with
      | none =>
        cases a₂ with
        | none => rfl
        | some j₂ =>
          have h1 := congrArg bi.height hind_eq
          rw [RootPairing.Base.affineSimpleRootIndex_none,
            RootPairing.Base.affineSimpleRootIndex_some] at h1
          change bi.height (Pi.reflectionPerm bi.highestRoot bi.highestRoot) = bi.height j₂ at h1
          rw [hneg, bi.height_one_of_mem_support j₂.2] at h1
          have := bi.isPos_iff.mp bi.isPos_highestRoot
          omega
      | some j₁ =>
        cases a₂ with
        | none =>
          have h1 := congrArg bi.height hind_eq
          rw [RootPairing.Base.affineSimpleRootIndex_none,
            RootPairing.Base.affineSimpleRootIndex_some] at h1
          change bi.height j₁ = bi.height (Pi.reflectionPerm bi.highestRoot bi.highestRoot) at h1
          rw [hneg, bi.height_one_of_mem_support j₁.2] at h1
          have := bi.isPos_iff.mp bi.isPos_highestRoot
          omega
        | some j₂ =>
          rw [RootPairing.Base.affineSimpleRootIndex_some,
            RootPairing.Base.affineSimpleRootIndex_some] at hind_eq
          exact congrArg some (Subtype.ext hind_eq)
    subst ha
    rfl
  let T : Finset (Fin 24 → ℚ) := Finset.univ.image φ
  have hT_mem (x : Fin 24 → ℚ) : x ∈ T ↔ x ∈ nearestVectors w := by
    rw [hchar x, Finset.mem_image]
    constructor
    · rintro ⟨⟨i, a⟩, -, rfl⟩
      refine ⟨i, a, ?_⟩
      simp [φ]
    · rintro ⟨i, a, hge⟩
      refine ⟨⟨i, a⟩, Finset.mem_univ _, ?_⟩
      have h1 := congrArg (fun v ↦ w - e.symm (g.symm v)) hge
      simpa [φ] using h1.symm
  have hT_card : T.card = 24 + r.components.length := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_sigma]
    have hcard_i (i : Fin r.components.length) :
        Fintype.card (Option ((r.componentType i).rationalBase
          (r.valid_componentType i)).support) = (r.componentType i).rank + 1 := by
      rw [Fintype.card_option, ← Fintype.card_congr
        ((r.componentType i).simpleSupportEquiv (r.valid_componentType i)), Fintype.card_fin]
    simp_rw [hcard_i, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    have hsum_rank : ∑ i : Fin r.components.length, (r.componentType i).rank = 24 := by
      cases r <;> decide
    rw [hsum_rank]
  let markOf : ι → ℚ := fun ⟨i, a⟩ ↦
    have : Nonempty (Fin (r.componentType i).numRoots) :=
      nonempty_fin_numRoots _ (r.valid_componentType i)
    (((r.componentType i).rationalBase (r.valid_componentType i)).affineMarks a : ℚ)
  let μ : (Fin 24 → ℚ) → ℚ := fun x ↦
    if h : ∃ p : ι, φ p = x then markOf h.choose else 0
  have hμ_apply (p : ι) : μ (φ p) = markOf p := by
    have h : ∃ q : ι, φ q = φ p := ⟨p, rfl⟩
    simp only [μ, h, ↓reduceDIte]
    exact congrArg markOf (hφ_inj h.choose_spec)
  have hμ_pos (x : Fin 24 → ℚ) (hx : x ∈ T) : 0 < μ x := by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
    rw [hμ_apply p]
    rcases p with ⟨i, a⟩
    have : Nonempty (Fin (r.componentType i).numRoots) :=
      nonempty_fin_numRoots _ (r.valid_componentType i)
    dsimp only [markOf]
    exact_mod_cast ((r.componentType i).rationalBase (r.valid_componentType i)).affineMarks_pos a
  have hμ_sum : ∑ x ∈ T, μ x • (x - w) = 0 := by
    rw [Finset.sum_image (fun p _ q _ h ↦ hφ_inj h)]
    have hinner : ∑ p : ι, μ (φ p) • (φ p - w) =
        -(e.symm (g.symm (∑ p : ι, markOf p •
          (have : Nonempty (Fin (r.componentType p.1).numRoots) :=
            nonempty_fin_numRoots _ (r.valid_componentType p.1)
          componentRoot r p.1
            (((r.componentType p.1).rationalBase
              (r.valid_componentType p.1)).affineSimpleRootIndex p.2))))) := by
      rw [map_sum, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hμ_apply p]
      rcases p with ⟨i, a⟩
      simp [φ, map_smul]
    rw [hinner]
    suffices hzero : ∑ p : ι, markOf p •
        (have : Nonempty (Fin (r.componentType p.1).numRoots) :=
          nonempty_fin_numRoots _ (r.valid_componentType p.1)
        componentRoot r p.1
          (((r.componentType p.1).rationalBase
            (r.valid_componentType p.1)).affineSimpleRootIndex p.2)) = 0 by
      rw [hzero, map_zero, map_zero, neg_zero]
    rw [Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have : Nonempty (Fin (r.componentType i).numRoots) :=
      nonempty_fin_numRoots _ (r.valid_componentType i)
    let P := (r.componentType i).rationalRootSystem (r.valid_componentType i)
    let b := (r.componentType i).rationalBase (r.valid_componentType i)
    funext j
    rw [Finset.sum_apply]
    by_cases hji : j = i
    · subst hji
      simp only [Pi.smul_apply, componentRoot_apply_self,
        ← coroot_rationalRootSystem_eq_rootLatticeRoot]
      rw [Fintype.sum_option]
      simp only [markOf, RootPairing.Base.affineMarks_none, Int.cast_one, one_smul,
        RootPairing.Base.affineSimpleRootIndex_none, RootPairing.Base.affineSimpleRootIndex_some,
        RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_self]
      have hcor : P.coroot b.highestRoot =
          ∑ s : b.support, (b.affineMarks (some s) : ℚ) • P.coroot s := by
        have hroot := b.root_highestRoot_eq_sum_affineMarks
        have hform_eq (x : Fin (r.componentType j).rank → ℚ) :
            ((r.componentType j).rootLattice (r.isSimplyLaced_componentType j)).form
              (P.coroot b.highestRoot -
                ∑ s : b.support, (b.affineMarks (some s) : ℚ) • P.coroot s) x = 0 := by
          rw [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply,
            ← root'_rationalRootSystem_eq_form_coroot]
          have h1 : P.root' b.highestRoot x =
              ∑ s : b.support, (b.affineMarks (some s) : ℚ) * P.root' s x := by
            rw [RootPairing.root', hroot, map_sum, LinearMap.sum_apply]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
          rw [h1, sub_eq_zero]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
            ← root'_rationalRootSystem_eq_form_coroot]
        by_contra hne
        have hd0 := sub_ne_zero.mpr hne
        have hpos : 0 < ((r.componentType j).rootLattice (r.isSimplyLaced_componentType j)).form
            (P.coroot b.highestRoot - ∑ s : b.support, (b.affineMarks (some s) : ℚ) • P.coroot s)
            (P.coroot b.highestRoot - ∑ s : b.support, (b.affineMarks (some s) : ℚ) • P.coroot s) :=
          ((r.componentType j).isPosDef_rootLattice (r.isSimplyLaced_componentType j)) _ hd0
        have hzero := hform_eq
          (P.coroot b.highestRoot - ∑ s : b.support, (b.affineMarks (some s) : ℚ) • P.coroot s)
        linarith
      change -P.coroot b.highestRoot +
        ∑ s : b.support, (b.affineMarks (some s) : ℚ) • P.coroot s = 0
      rw [← hcor, neg_add_cancel]
    · refine Finset.sum_eq_zero fun a _ ↦ ?_
      simp [componentRoot_apply_ne r i j _ hji]
  have hspan : Submodule.span ℚ ((fun x ↦ x - w) '' (T : Set (Fin 24 → ℚ))) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let u := g (e v)
    have hu_eq : u = ∑ i : Fin r.components.length, ∑ j : Fin (r.componentType i).rank,
        u i j • componentRoot r i
          ((r.componentType i).simpleIndex (r.valid_componentType i) j) := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · rw [Finset.sum_apply]
        ext m
        simp only [Finset.sum_apply, Pi.smul_apply, componentRoot_apply_self,
          ← coroot_rationalRootSystem_eq_rootLatticeRoot,
          DynkinType.coroot_rationalRootSystem_simpleIndex, Pi.single_apply, smul_eq_mul]
        simp
      · intro i' _ hi'
        rw [Finset.sum_apply]
        exact Finset.sum_eq_zero fun j _ ↦ by
          simp [componentRoot_apply_ne r i' i _ (Ne.symm hi')]
      · intro h
        exact absurd (Finset.mem_univ i) h
    have hv_eq : v = ∑ i : Fin r.components.length, ∑ j : Fin (r.componentType i).rank,
        (-u i j) • (φ ⟨i, some ((r.componentType i).simpleSupportEquiv
          (r.valid_componentType i) j)⟩ - w) := by
      have h1 := congrArg (fun y ↦ e.symm (g.symm y)) hu_eq
      simp only [u, g.symm_apply_apply, e.symm_apply_apply, map_sum, map_smul] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have : Nonempty (Fin (r.componentType i).numRoots) :=
        nonempty_fin_numRoots _ (r.valid_componentType i)
      simp only [u, φ, sub_sub_cancel_left, smul_neg, neg_smul, neg_neg,
        RootPairing.Base.affineSimpleRootIndex_some, DynkinType.coe_simpleSupportEquiv]
    rw [hv_eq]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    let p : ι := ⟨i, some ((r.componentType i).simpleSupportEquiv (r.valid_componentType i) j)⟩
    exact ⟨φ p, Finset.mem_coe.mpr (Finset.mem_image_of_mem φ (Finset.mem_univ p)), rfl⟩
  exact ⟨hord, T, μ, hT_mem, hT_card, hμ_pos, hμ_sum, hspan⟩

/-- **Connected component size bound on `nearestVectors w`**: for a norm-`2` deep hole `w` of type
`r` (admitting a positive convex relation), any subset `U ⊆ nearestVectors w` that is connected in
the non-orthogonality graph `⟨x - w, y - w⟩ ≠ 0` has cardinality at most
`1 + (r.componentType i).rank` for some component `i` of `r`. -/
theorem exists_component_card_le_of_connected_nearestVectors {w : Fin 24 → ℚ}
    (hw : leechLattice.form w w = 2)
    (r : RootfulNiemeierType)
    (e : Isometry (vectorNeighbor leechLattice w ⟨2, by exact_mod_cast hw.symm⟩) r.lattice)
    (s : Finset (Fin 24 → ℚ)) (c : (Fin 24 → ℚ) → ℚ)
    (hs_ne : s.Nonempty)
    (hs_sub : ∀ x ∈ s, x ∈ leechLattice.carrier ∧ leechLattice.form (x - w) (x - w) = 2)
    (hc_pos : ∀ x ∈ s, 0 < c x)
    (hsum0 : ∑ x ∈ s, c x • (x - w) = 0)
    (U : Finset (Fin 24 → ℚ)) (hU_ne : U.Nonempty)
    (hU_sub : ∀ x ∈ U, x ∈ nearestVectors w)
    (hU_conn : ∀ x ∈ U, ∀ y ∈ U,
      Relation.ReflTransGen (fun a b ↦ a ∈ U ∧ b ∈ U ∧
        leechLattice.form (a - w) (b - w) ≠ 0) x y) :
    ∃ i : Fin r.components.length, U.card ≤ (r.componentType i).rank + 1 := by
  classical
  obtain ⟨_, u₀, g, q, _, _, _, _, _, _, hchar⟩ :=
    alcoveRigidity_core hw r e s c hs_ne hs_sub hc_pos hsum0
  have hcomp (x : {x // x ∈ U}) :
      ∃ (i : Fin r.components.length)
        (a : Option ((r.componentType i).rationalBase (r.valid_componentType i)).support),
        have : Nonempty (Fin (r.componentType i).numRoots) :=
          nonempty_fin_numRoots _ (r.valid_componentType i)
        g (e (w - x.1)) = componentRoot r i
          (((r.componentType i).rationalBase (r.valid_componentType i)).affineSimpleRootIndex a) :=
    (hchar x.1).mp (hU_sub x.1 x.2)
  choose comp_u node_u hge_u using hcomp
  obtain ⟨x₀, hx₀⟩ := hU_ne
  let i0 := comp_u ⟨x₀, hx₀⟩
  have hsame_step {a b : Fin 24 → ℚ} (ha : a ∈ U) (hb : b ∈ U)
      (hpair : leechLattice.form (a - w) (b - w) ≠ 0) :
      comp_u ⟨a, ha⟩ = comp_u ⟨b, hb⟩ := by
    by_contra hne
    have h1 : leechLattice.form (a - w) (b - w) =
        r.lattice.form (g (e (w - a))) (g (e (w - b))) := by
      have ha' : a - w = -(w - a) := by abel
      have hb' : b - w = -(w - b) := by abel
      rw [ha', hb', map_neg, map_neg, LinearMap.neg_apply, neg_neg, g.map_app, e.map_app,
        vectorNeighbor_form]
    rw [h1, hge_u ⟨a, ha⟩, hge_u ⟨b, hb⟩, r.lattice_form, pi_form, piForm_apply] at hpair
    refine hpair (Finset.sum_eq_zero fun j _ ↦ ?_)
    by_cases hja : j = comp_u ⟨a, ha⟩
    · have hjb : j ≠ comp_u ⟨b, hb⟩ := hja ▸ hne
      rw [componentRoot_apply_ne r _ j _ hjb, map_zero]
    · rw [componentRoot_apply_ne r _ j _ hja, map_zero, LinearMap.zero_apply]
  have hsame (y : Fin 24 → ℚ) (hy : y ∈ U) : comp_u ⟨y, hy⟩ = i0 := by
    have hrel := hU_conn x₀ hx₀ y hy
    induction hrel with
    | refl => rfl
    | @tail b c _ hbc ih =>
      exact (hsame_step hbc.1 hbc.2.1 hbc.2.2).symm.trans (ih hbc.1)
  let ψ : {x // x ∈ U} →
      Option ((r.componentType i0).rationalBase (r.valid_componentType i0)).support :=
    fun x ↦ (hsame x.1 x.2) ▸ node_u x
  have hcast_comp (i j : Fin r.components.length) (h : i = j)
      (a : Option ((r.componentType i).rationalBase (r.valid_componentType i)).support) :
      (have : Nonempty (Fin (r.componentType i).numRoots) :=
        nonempty_fin_numRoots _ (r.valid_componentType i)
      componentRoot r i
        (((r.componentType i).rationalBase (r.valid_componentType i)).affineSimpleRootIndex a)) =
      (have : Nonempty (Fin (r.componentType j).numRoots) :=
        nonempty_fin_numRoots _ (r.valid_componentType j)
      componentRoot r j
        (((r.componentType j).rationalBase (r.valid_componentType j)).affineSimpleRootIndex
          (h ▸ a))) := by
    subst h
    rfl
  have hψ_inj : Function.Injective ψ := by
    intro x y heq
    have hx_eq := (hge_u x).trans (hcast_comp (comp_u x) i0 (hsame x.1 x.2) (node_u x))
    have hy_eq := (hge_u y).trans (hcast_comp (comp_u y) i0 (hsame y.1 y.2) (node_u y))
    change g (e (w - x.1)) = _ at hx_eq
    change g (e (w - y.1)) = _ at hy_eq
    have hxy : g (e (w - x.1)) = g (e (w - y.1)) := by
      rw [hx_eq, hy_eq]
      exact congrArg (fun a ↦
        have : Nonempty (Fin (r.componentType i0).numRoots) :=
          nonempty_fin_numRoots _ (r.valid_componentType i0)
        componentRoot r i0
          (((r.componentType i0).rationalBase (r.valid_componentType i0)).affineSimpleRootIndex a))
        heq
    have hwx : w - x.1 = w - y.1 := e.injective (g.injective hxy)
    apply Subtype.ext
    have hsub := congrArg (fun v ↦ w - v) hwx
    simpa using hsub
  refine ⟨i0, ?_⟩
  have hcard := Fintype.card_le_of_injective ψ hψ_inj
  rw [Fintype.card_coe, Fintype.card_option,
    ← Fintype.card_congr ((r.componentType i0).simpleSupportEquiv (r.valid_componentType i0)),
    Fintype.card_fin] at hcard
  exact hcard

/-- **Affine-isometry uniqueness of Leech deep holes**: two norm-`2` Leech deep holes admitting
positive convex combinations of nearest lattice vectors are equivalent modulo `Λ ⋊ O(Λ)` if and
only if their Kneser vector neighbors are isometric. -/
theorem areEquivalentLeechDeepHoles_iff_of_convexRelation
    {w₁ w₂ : Fin 24 → ℚ}
    (hw₁ : leechLattice.form w₁ w₁ = 2) (hw₂ : leechLattice.form w₂ w₂ = 2)
    (s₁ : Finset (Fin 24 → ℚ)) (c₁ : (Fin 24 → ℚ) → ℚ)
    (hs₁_ne : s₁.Nonempty)
    (hs₁_sub : ∀ x ∈ s₁, x ∈ leechLattice.carrier ∧ leechLattice.form (x - w₁) (x - w₁) = 2)
    (hc₁_pos : ∀ x ∈ s₁, 0 < c₁ x)
    (hsum₁ : ∑ x ∈ s₁, c₁ x • (x - w₁) = 0)
    (s₂ : Finset (Fin 24 → ℚ)) (c₂ : (Fin 24 → ℚ) → ℚ)
    (hs₂_ne : s₂.Nonempty)
    (hs₂_sub : ∀ x ∈ s₂, x ∈ leechLattice.carrier ∧ leechLattice.form (x - w₂) (x - w₂) = 2)
    (hc₂_pos : ∀ x ∈ s₂, 0 < c₂ x)
    (hsum₂ : ∑ x ∈ s₂, c₂ x • (x - w₂) = 0) :
    AreEquivalentLeechDeepHoles w₁ w₂ ↔
      Nonempty (Isometry
        (vectorNeighbor leechLattice w₁ ⟨2, by exact_mod_cast hw₁.symm⟩)
        (vectorNeighbor leechLattice w₂ ⟨2, by exact_mod_cast hw₂.symm⟩)) := by
  let N₁ := vectorNeighbor leechLattice w₁ ⟨2, by exact_mod_cast hw₁.symm⟩
  let N₂ := vectorNeighbor leechLattice w₂ ⟨2, by exact_mod_cast hw₂.symm⟩
  rw [areEquivalentLeechDeepHoles_def]
  constructor
  · rintro ⟨g, x, hxΛ, hgx⟩
    have hx_ker : x ∈ kerPairingSubmodule leechLattice w₂ := by
      rw [mem_kerPairingSubmodule_iff]
      refine ⟨hxΛ, ?_⟩
      obtain ⟨kx, hkx⟩ := isEven_leechLattice.exists_norm_eq_two_mul ⟨x, hxΛ⟩
      rw [norm_apply] at hkx
      refine ⟨kx, ?_⟩
      have h1 : leechLattice.form (w₂ - x) (w₂ - x) = 2 := by
        have hsub : w₂ - x = g w₁ := by rw [← hgx]; abel
        rw [hsub, g.map_app, hw₁]
      have hexp : leechLattice.form (w₂ - x) (w₂ - x) =
          leechLattice.form w₂ w₂ - 2 * leechLattice.form x w₂ + leechLattice.form x x := by
        simp only [map_sub, LinearMap.sub_apply, leechLattice.isSymm.eq w₂ x]
        ring
      linarith
    have hker_map : (kerPairingSubmodule leechLattice w₁).map
        (g.toLinearEquiv.restrictScalars ℤ).toLinearMap =
        kerPairingSubmodule leechLattice w₂ := by
      ext y
      simp only [Submodule.mem_map, LinearEquiv.restrictScalars_toLinearMap,
        LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap, Isometry.coe_toLinearEquiv,
        mem_kerPairingSubmodule_iff]
      constructor
      · rintro ⟨a, ⟨haΛ, za, hza⟩, rfl⟩
        obtain ⟨zax, hzax⟩ := Submodule.mem_one.mp
          (leechLattice.form_mem_one ⟨g a, (g.apply_mem_carrier_iff a).mpr haΛ⟩ ⟨x, hxΛ⟩)
        refine ⟨(g.apply_mem_carrier_iff a).mpr haΛ, za + zax, ?_⟩
        rw [← hgx, map_add, g.map_app, ← hza]
        have hzax' : leechLattice.form (g a) x = (zax : ℚ) := by simpa [eq_intCast] using hzax.symm
        rw [hzax']
        push_cast
        ring
      · rintro ⟨hyΛ, zy, hzy⟩
        obtain ⟨zyx, hzyx⟩ := Submodule.mem_one.mp
          (leechLattice.form_mem_one ⟨y, hyΛ⟩ ⟨x, hxΛ⟩)
        refine ⟨g.symm y, ⟨(g.symm.apply_mem_carrier_iff y).mpr hyΛ, zy - zyx, ?_⟩,
          g.apply_symm_apply y⟩
        have h1 : leechLattice.form (g.symm y) w₁ = leechLattice.form y (g w₁) := by
          have := g.map_app (g.symm y) w₁
          rw [g.apply_symm_apply] at this
          exact this.symm
        have hgw1 : g w₁ = w₂ - x := by rw [← hgx]; abel
        rw [h1, hgw1, map_sub, ← hzy]
        have hzyx' : leechLattice.form y x = (zyx : ℚ) := by simpa [eq_intCast] using hzyx.symm
        rw [hzyx']
        push_cast
        ring
    refine ⟨⟨⟨(g : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)), fun a b ↦ by
      rw [vectorNeighbor_form, vectorNeighbor_form]; exact g.map_app a b⟩, ?_⟩⟩
    rw [vectorNeighbor_carrier, vectorNeighbor_carrier, vectorNeighborCarrier_def,
      vectorNeighborCarrier_def, Submodule.map_sup, hker_map, Submodule.map_span,
      Set.image_singleton]
    refine le_antisymm ?_ ?_
    · refine sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
      have hgw1 : (g.toLinearEquiv.restrictScalars ℤ).toLinearMap w₁ = w₂ - x := by
        change g w₁ = w₂ - x
        rw [← hgx]
        abel
      rw [hgw1, sub_eq_add_neg, add_comm]
      exact Submodule.add_mem_sup (neg_mem hx_ker) (Submodule.mem_span_singleton_self w₂)
    · refine sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
      have hw₂_eq : x + (g.toLinearEquiv.restrictScalars ℤ).toLinearMap w₁ = w₂ := by
        change x + g w₁ = w₂; rw [← hgx]; abel
      have hmem := Submodule.add_mem_sup hx_ker
        (Submodule.mem_span_singleton_self ((g.toLinearEquiv.restrictScalars ℤ).toLinearMap w₁))
      rwa [hw₂_eq] at hmem
  · rintro ⟨φ⟩
    have hN1_even : N₁.IsEven :=
      isEven_vectorNeighbor isEven_leechLattice _ ⟨1, by rw [hw₁]; norm_num⟩
    have hN1_pos : N₁.IsPosDef := fun v hv ↦ by
      change 0 < N₁.form v v; rw [vectorNeighbor_form]; exact isPosDef_leechLattice v hv
    obtain ⟨d1, hd1_2, hd1_mem, hd1_min⟩ := exists_exact_order_of_norm_two hw₁
    have hN1_unim : N₁.IsUnimodular :=
      isUnimodular_vectorNeighbor (by omega) hd1_mem hd1_min isUnimodular_leechLattice _
    have hN1_rank : Module.finrank ℤ N₁ = 24 := by
      have hfull : N₁.carrier.IsFullLattice ℚ := inferInstance
      simpa [Module.finrank_fin_fun] using hfull.finrank_eq
    have hN1_root : (N₁.vectorsOfNorm 2).Nonempty := by
      have hw₁_N₁ : w₁ ∈ N₁.carrier := by
        rw [vectorNeighbor_carrier, vectorNeighborCarrier_def]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self w₁)
      exact ⟨⟨w₁, hw₁_N₁⟩,
        mem_vectorsOfNorm.mpr (by rw [norm_apply, vectorNeighbor_form]; exact hw₁)⟩
    obtain ⟨r, ⟨e₁⟩, -⟩ :=
      existsUnique_rootfulNiemeierType_of_hasRoot N₁ hN1_pos hN1_even hN1_unim hN1_rank hN1_root
    let e₂ : Isometry N₂ r.lattice := φ.symm.trans e₁
    obtain ⟨_, u₁, g₁, q₁, hu₁_mem, ⟨k₁, hk₁⟩, hΛ₁, hker₁, hq₁_mem, hz₁, -⟩ :=
      alcoveRigidity_core hw₁ r e₁ s₁ c₁ hs₁_ne hs₁_sub hc₁_pos hsum₁
    obtain ⟨_, u₂, g₂, q₂, hu₂_mem, ⟨k₂, hk₂⟩, hΛ₂, hker₂, hq₂_mem, hz₂, -⟩ :=
      alcoveRigidity_core hw₂ r e₂ s₂ c₂ hs₂_ne hs₂_sub hc₂_pos hsum₂
    set z := alcoveCenter r
    set v₁ := g₁ (e₁ u₁)
    set v₂ := g₂ (e₂ u₂)
    have hv₁_eq : v₁ = z - q₁ := eq_sub_of_add_eq hz₁
    have hv₂_eq : v₂ = z - q₂ := eq_sub_of_add_eq hz₂
    have hq_diff_z : ∃ m : ℤ, r.lattice.form (q₁ - q₂) z = (m : ℚ) := by
      obtain ⟨m1, hm1⟩ := isEven_leechLattice.exists_norm_eq_two_mul ⟨u₁, hu₁_mem⟩
      obtain ⟨m2, hm2⟩ := isEven_leechLattice.exists_norm_eq_two_mul ⟨u₂, hu₂_mem⟩
      obtain ⟨mq1, hmq1⟩ := (r.isEven_lattice).exists_norm_eq_two_mul
        ⟨q₁, r.rootLattice_carrier_le_lattice_carrier hq₁_mem⟩
      obtain ⟨mq2, hmq2⟩ := (r.isEven_lattice).exists_norm_eq_two_mul
        ⟨q₂, r.rootLattice_carrier_le_lattice_carrier hq₂_mem⟩
      rw [norm_apply] at hm1 hm2 hmq1 hmq2
      have hv1_norm : r.lattice.form v₁ v₁ = 2 * (m1 : ℚ) := by
        rw [g₁.map_app, e₁.map_app, vectorNeighbor_form, hm1]
      have hv2_norm : r.lattice.form v₂ v₂ = 2 * (m2 : ℚ) := by
        rw [g₂.map_app, e₂.map_app, vectorNeighbor_form, hm2]
      have hcalc : r.lattice.form v₁ v₁ - r.lattice.form v₂ v₂ =
          r.lattice.form q₁ q₁ - r.lattice.form q₂ q₂ - 2 * r.lattice.form (q₁ - q₂) z := by
        rw [hv₁_eq, hv₂_eq]
        simp only [map_sub, LinearMap.sub_apply, r.lattice.isSymm.eq z q₁, r.lattice.isSymm.eq z q₂]
        ring
      exact ⟨mq1 - mq2 - (m1 - m2), by push_cast; linarith⟩
    have hq_diff_mem : q₁ - q₂ ∈ r.lattice.carrier :=
      sub_mem (r.rootLattice_carrier_le_lattice_carrier hq₁_mem)
        (r.rootLattice_carrier_le_lattice_carrier hq₂_mem)
    have hker_v : kerPairingSubmodule r.lattice v₁ = kerPairingSubmodule r.lattice v₂ := by
      ext y
      simp only [mem_kerPairingSubmodule_iff]
      constructor
      · rintro ⟨hy, zy, hzy⟩
        obtain ⟨zq, hzq⟩ := Submodule.mem_one.mp
          (r.lattice.form_mem_one ⟨y, hy⟩ ⟨q₁ - q₂, hq_diff_mem⟩)
        refine ⟨hy, zy + zq, ?_⟩
        have hv_diff : v₂ = v₁ + (q₁ - q₂) := by rw [hv₁_eq, hv₂_eq]; abel
        rw [hv_diff, map_add, ← hzy, show r.lattice.form y (q₁ - q₂) = (zq : ℚ) by
          simpa [eq_intCast] using hzq.symm]
        push_cast; ring
      · rintro ⟨hy, zy, hzy⟩
        obtain ⟨zq, hzq⟩ := Submodule.mem_one.mp
          (r.lattice.form_mem_one ⟨y, hy⟩ ⟨q₁ - q₂, hq_diff_mem⟩)
        refine ⟨hy, zy - zq, ?_⟩
        have hv_diff : v₁ = v₂ - (q₁ - q₂) := by rw [hv₁_eq, hv₂_eq]; abel
        rw [hv_diff, map_sub, ← hzy, show r.lattice.form y (q₁ - q₂) = (zq : ℚ) by
          simpa [eq_intCast] using hzq.symm]
        push_cast; ring
    have hq_diff_ker : q₁ - q₂ ∈ kerPairingSubmodule r.lattice v₂ := by
      obtain ⟨mz, hmz⟩ := hq_diff_z
      obtain ⟨mq, hmq⟩ := Submodule.mem_one.mp
        (r.lattice.form_mem_one ⟨q₁ - q₂, hq_diff_mem⟩
          ⟨q₂, r.rootLattice_carrier_le_lattice_carrier hq₂_mem⟩)
      rw [mem_kerPairingSubmodule_iff]
      refine ⟨hq_diff_mem, mz - mq, ?_⟩
      rw [hv₂_eq, map_sub, hmz, show r.lattice.form (q₁ - q₂) q₂ = (mq : ℚ) by
        simpa [eq_intCast] using hmq.symm]
      push_cast; ring
    have hvec_eq : vectorNeighborCarrier r.lattice v₁ = vectorNeighborCarrier r.lattice v₂ := by
      rw [vectorNeighborCarrier_def, vectorNeighborCarrier_def, hker_v]
      have hv1_eq' : -(q₁ - q₂) + v₂ = v₁ := by rw [hv₁_eq, hv₂_eq]; abel
      have hv2_eq' : (q₁ - q₂) + v₁ = v₂ := by rw [hv₁_eq, hv₂_eq]; abel
      refine le_antisymm ?_ ?_
      · refine sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
        have hmem := Submodule.add_mem_sup (neg_mem hq_diff_ker)
          (Submodule.mem_span_singleton_self v₂)
        rwa [hv1_eq'] at hmem
      · refine sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
        have hmem := Submodule.add_mem_sup hq_diff_ker (Submodule.mem_span_singleton_self v₁)
        rwa [hv2_eq'] at hmem
    let f₁ : Isometry N₁ r.lattice := e₁.trans g₁
    let f₂ : Isometry N₂ r.lattice := e₂.trans g₂
    have hmap_vn (k : Fin 2) :
        match k with
        | 0 => leechLattice.carrier.map (f₁.toLinearEquiv.restrictScalars ℤ).toLinearMap =
            vectorNeighborCarrier r.lattice v₁
        | 1 => leechLattice.carrier.map (f₂.toLinearEquiv.restrictScalars ℤ).toLinearMap =
            vectorNeighborCarrier r.lattice v₂ := by
      have hgen (N : IntegralLattice (Fin 24 → ℚ)) (f : Isometry N r.lattice) (u : Fin 24 → ℚ) :
          (vectorNeighborCarrier N u).map (f.toLinearEquiv.restrictScalars ℤ).toLinearMap =
            vectorNeighborCarrier r.lattice (f u) := by
        rw [vectorNeighborCarrier_def, vectorNeighborCarrier_def, Submodule.map_sup,
          Submodule.map_span, Set.image_singleton]
        congr 1; ext y
        simp only [Submodule.mem_map, LinearEquiv.restrictScalars_toLinearMap,
          LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap, Isometry.coe_toLinearEquiv,
          mem_kerPairingSubmodule_iff]
        constructor
        · rintro ⟨a, ⟨haN, za, hza⟩, rfl⟩
          exact ⟨(f.apply_mem_carrier_iff a).mpr haN, za, by rw [f.map_app, hza]⟩
        · rintro ⟨hyR, zy, hzy⟩
          refine ⟨f.symm y, ⟨(f.symm.apply_mem_carrier_iff y).mpr hyR, zy, ?_⟩,
            f.apply_symm_apply y⟩
          have := f.map_app (f.symm y) u
          rw [f.apply_symm_apply] at this
          rw [← this, hzy]
      fin_cases k
      · simpa only [hΛ₁, f₁, v₁, Isometry.trans_apply] using hgen N₁ f₁ u₁
      · simpa only [hΛ₂, f₂, v₂, Isometry.trans_apply] using hgen N₂ f₂ u₂
    let τ_iso : Isometry N₁ N₂ := f₁.trans f₂.symm
    let τ : Isometry leechLattice leechLattice :=
      { toLinearEquiv := (τ_iso : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ))
        map_app' := fun a b ↦ by
          have := τ_iso.map_app a b; rwa [vectorNeighbor_form, vectorNeighbor_form] at this
        map_carrier := by
          have h1 := hmap_vn 0
          have h2 := hmap_vn 1
          have hcomp : (τ_iso.toLinearEquiv.restrictScalars ℤ).toLinearMap =
              (f₂.symm.toLinearEquiv.restrictScalars ℤ).toLinearMap.comp
                (f₁.toLinearEquiv.restrictScalars ℤ).toLinearMap :=
            LinearMap.ext fun x ↦ Isometry.trans_apply f₁ f₂.symm x
          rw [hcomp, Submodule.map_comp, h1, hvec_eq, ← h2, ← Submodule.map_comp]
          have hid : (f₂.symm.toLinearEquiv.restrictScalars ℤ).toLinearMap.comp
              (f₂.toLinearEquiv.restrictScalars ℤ).toLinearMap = LinearMap.id :=
            LinearMap.ext fun x ↦ f₂.symm_apply_apply x
          rw [hid, Submodule.map_id] }
    have hw₁_N₁ : w₁ ∈ N₁.carrier := by
      rw [vectorNeighbor_carrier, vectorNeighborCarrier_def]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self w₁)
    have hdiff_N₂ : w₂ - τ w₁ ∈ N₂.carrier := by
      have hw₂_N₂ : w₂ ∈ N₂.carrier := by
        rw [vectorNeighbor_carrier, vectorNeighborCarrier_def]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self w₂)
      exact sub_mem hw₂_N₂ ((τ_iso.apply_mem_carrier_iff w₁).mpr hw₁_N₁)
    have hdiff_ker : w₂ - τ w₁ ∈ kerPairingSubmodule N₂ u₂ := by
      obtain ⟨zq, hzq⟩ := Submodule.mem_one.mp
        (r.lattice.form_mem_one ⟨f₁ w₁, (f₁.apply_mem_carrier_iff w₁).mpr hw₁_N₁⟩
          ⟨q₁ - q₂, hq_diff_mem⟩)
      rw [mem_kerPairingSubmodule_iff]
      refine ⟨hdiff_N₂, k₂ - k₁ - zq, ?_⟩
      rw [vectorNeighbor_form, map_sub, LinearMap.sub_apply, leechLattice.isSymm.eq w₂ u₂, hk₂]
      have hτ_pair : leechLattice.form (τ w₁) u₂ = r.lattice.form (f₁ w₁) v₂ := by
        rw [show τ w₁ = f₂.symm (f₁ w₁) from Isometry.trans_apply f₁ f₂.symm w₁]
        have h2 := f₂.map_app (f₂.symm (f₁ w₁)) u₂
        rw [f₂.apply_symm_apply, vectorNeighbor_form] at h2
        rw [show v₂ = f₂ u₂ from (Isometry.trans_apply e₂ g₂ u₂).symm]; exact h2.symm
      have hv_diff : v₂ = v₁ + (q₁ - q₂) := by rw [hv₁_eq, hv₂_eq]; abel
      have hv1_pair : r.lattice.form (f₁ w₁) v₁ = leechLattice.form u₁ w₁ := by
        have h := f₁.map_app w₁ u₁
        rw [vectorNeighbor_form, leechLattice.isSymm.eq w₁ u₁] at h
        rw [show v₁ = f₁ u₁ from (Isometry.trans_apply e₁ g₁ u₁).symm]; exact h
      have hzq' : r.lattice.form (f₁ w₁) (q₁ - q₂) = (zq : ℚ) := by
        simpa [eq_intCast] using hzq.symm
      rw [hτ_pair, hv_diff, map_add, hv1_pair, hk₁, hzq']; push_cast; ring
    exact ⟨τ, w₂ - τ w₁,
      by rw [hΛ₂, vectorNeighborCarrier_def]; exact Submodule.mem_sup_left hdiff_ker, by abel⟩

end PaperLib.LinearAlgebra.IntegralLattice.DeepHole
