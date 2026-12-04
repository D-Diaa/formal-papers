module

public import PaperLib.Computability.ProofComplexity.CountPrinciple
public import PaperLib.Computability.ProofComplexity.CountPrincipleExpander
public import CslibFrontier.Logics.Propositional.Tseitin

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expander Gadget Reduction from Tseitin Formulas to `Count₂`

This module embeds a connected simple degree-`≤ 3` expander into `Fin n` (for odd `n ≥ 1000000`)
via six local matching gadgets, producing a subgraph of `K_n` with at most `2 * n` active edges,
vertex degree at most `3`, isolated matched pairs on leftover vertices, and uniform degree-`≤ 2`
gadget polynomials in the Tseitin edge variables.

All definitions and results are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.ProofComplexity.gadgetSize`, `PaperLib.ProofComplexity.gadgetIntActive`,
  `PaperLib.ProofComplexity.gadgetIntBit`, `PaperLib.ProofComplexity.gadgetIntPoly`: the six
  bounded-degree local matching gadgets for `(deg, charge) ∈ {1, 2, 3} × Bool`.

## Main results

* `PaperLib.ProofComplexity.exists_count2_gadget_embedding`: for every commutative ring `R` and
  every odd `n ≥ 1000000`, embeds a connected simple degree-`≤ 3` expander with linear
  `minBalancedCut` into `Fin n` with at most `2 * n` active edges and degree-`≤ 2` gadget
  polynomials over `R`.

## References

* S. Buss, D. Grigoriev, R. Impagliazzo, and T. Pitassi, *Linear gaps between degrees for the
  polynomial calculus modulo distinct primes*, Journal of Symbolic Logic 66(1), 2001, pp. 1–25.
* D. Grigoriev, *Linear lower bound on degrees of Positivstellensatz calculus proofs for the
  parity*, Theoretical Computer Science 259(1–2), 2001, pp. 613–622.
-/

public section

namespace PaperLib.ProofComplexity

open Cslib Cslib.Logic.PL MvPolynomial Finset

/-! ### 2. Six-row local matching gadgets (`deg ∈ {1, 2, 3}`, `charge ∈ Bool`) -/

section LocalGadget

/-- Number of vertices in the local matching gadget for vertex degree `d ∈ {1, 2, 3}` and charge
`c : Bool`. Always satisfies `d ≤ gadgetSize d c ≤ 4` and `gadgetSize d c % 2 = c.toNat`. -/
@[expose] def gadgetSize (d : ℕ) (c : Bool) : ℕ :=
  match d, c with
  | 1, false => 2
  | 1, true  => 1
  | 2, false => 2
  | 2, true  => 3
  | _, false => 4
  | _, true  => 3

/-- Whether the internal pair `(a, b)` (`a < b < gadgetSize d c`) is an active edge of the
gadget. -/
@[expose] def gadgetIntActive (d : ℕ) (c : Bool) (a b : ℕ) : Bool :=
  match d, c, a, b with
  | 1, false, 0, 1 => true
  | 2, false, 0, 1 => true
  | 2, true, 0, 2 => true
  | 2, true, 1, 2 => true
  | 3, false, 0, 3 => true
  | 3, false, 1, 3 => true
  | 3, false, 2, 3 => true
  | 3, false, 1, 2 => true
  | 3, true, 1, 2 => true
  | 3, true, 0, 2 => true
  | 3, true, 0, 1 => true
  | _, _, _, _ => false

/-- Boolean edge value assigned to internal pair `(a, b)` (`a < b`) of gadget `(d, c)` given
incident external edge bits `x : Fin 3 → Bool`. -/
@[expose] def gadgetIntBit (d : ℕ) (c : Bool) (a b : ℕ) (x : Fin 3 → Bool) : Bool :=
  match d, c, a, b with
  | 1, false, 0, 1 => !(x 0)
  | 2, false, 0, 1 => !(x 0)
  | 2, true, 0, 2 => x 1
  | 2, true, 1, 2 => x 0
  | 3, false, 0, 3 => !(x 0)
  | 3, false, 1, 3 => x 0 && x 2
  | 3, false, 2, 3 => x 0 && x 1
  | 3, false, 1, 2 => !(x 1) && !(x 2)
  | 3, true, 1, 2 => !(x 1) && !(x 2)
  | 3, true, 0, 2 => !(x 0) && !(x 2)
  | 3, true, 0, 1 => !(x 0) && !(x 1)
  | _, _, _, _ => false

/-- Degree-`≤ 2` polynomial assigning internal pair `(a, b)` (`a < b`) of gadget `(d, c)` from
degree-`≤ 1` port polynomials `val : Fin 3 → MvPolynomial σ R`. -/
@[expose] noncomputable def gadgetIntPoly {σ R : Type*} [CommRing R]
    (d : ℕ) (c : Bool) (a b : ℕ) (val : Fin 3 → MvPolynomial σ R) : MvPolynomial σ R :=
  match d, c, a, b with
  | 1, false, 0, 1 => 1 - val 0
  | 2, false, 0, 1 => 1 - val 0
  | 2, true, 0, 2 => val 1
  | 2, true, 1, 2 => val 0
  | 3, false, 0, 3 => 1 - val 0
  | 3, false, 1, 3 => val 0 * val 2
  | 3, false, 2, 3 => val 0 * val 1
  | 3, false, 1, 2 => (1 - val 1) * (1 - val 2)
  | 3, true, 1, 2 => (1 - val 1) * (1 - val 2)
  | 3, true, 0, 2 => (1 - val 0) * (1 - val 2)
  | 3, true, 0, 1 => (1 - val 0) * (1 - val 1)
  | _, _, _, _ => 0

/-- Parity of `gadgetSize d c` matches `c`. -/
@[simp] theorem gadgetSize_mod_two (d : ℕ) (c : Bool) : gadgetSize d c % 2 = c.toNat := by
  rcases d with _ | _ | _ | _ | d <;> cases c <;> simp [gadgetSize]

/-- `gadgetSize d c ≤ 4` for all `d, c`. -/
theorem gadgetSize_le_four (d : ℕ) (c : Bool) : gadgetSize d c ≤ 4 := by
  rcases d with _ | _ | _ | _ | d <;> cases c <;> simp [gadgetSize]

/-- For `1 ≤ d ≤ 3`, `d ≤ gadgetSize d c`. -/
theorem le_gadgetSize {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (c : Bool) : d ≤ gadgetSize d c := by
  match d, c with
  | 1, false | 1, true | 2, false | 2, true | 3, false | 3, true => simp [gadgetSize]

/-- `gadgetIntPoly` has total degree at most `2` whenever each `val r` has total degree at
most `1`. -/
theorem totalDegree_gadgetIntPoly_le {σ R : Type*} [CommRing R]
    (d : ℕ) (c : Bool) (a b : ℕ) (val : Fin 3 → MvPolynomial σ R)
    (hval : ∀ r, (val r).totalDegree ≤ 1) :
    (gadgetIntPoly d c a b val).totalDegree ≤ 2 := by
  have h1m : ∀ r, (1 - val r).totalDegree ≤ 1 := fun r =>
    (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_one]; omega) (hval r))
  have hmul : ∀ p q : MvPolynomial σ R, p.totalDegree ≤ 1 → q.totalDegree ≤ 1 →
      (p * q).totalDegree ≤ 2 := fun p q hp hq => (totalDegree_mul p q).trans (by omega)
  unfold gadgetIntPoly
  split
  · exact (h1m 0).trans (by omega)
  · exact (h1m 0).trans (by omega)
  · exact (hval 1).trans (by omega)
  · exact (hval 0).trans (by omega)
  · exact (h1m 0).trans (by omega)
  · exact hmul _ _ (hval 0) (hval 2)
  · exact hmul _ _ (hval 0) (hval 1)
  · exact hmul _ _ (h1m 1) (h1m 2)
  · exact hmul _ _ (h1m 1) (h1m 2)
  · exact hmul _ _ (h1m 0) (h1m 2)
  · exact hmul _ _ (h1m 0) (h1m 1)
  · simp

/-- Evaluating `gadgetIntPoly` at a Boolean point matching `x : Fin 3 → Bool` recovers
`gadgetIntBit`. -/
theorem eval_gadgetIntPoly {σ R : Type*} [CommRing R]
    (d : ℕ) (c : Bool) (a b : ℕ) (val : Fin 3 → MvPolynomial σ R)
    (pt : σ → R) (x : Fin 3 → Bool)
    (hpt : ∀ r, MvPolynomial.eval pt (val r) = if x r then 1 else 0) :
    MvPolynomial.eval pt (gadgetIntPoly d c a b val) =
      if gadgetIntBit d c a b x then 1 else 0 := by
  have h1 : ∀ r, MvPolynomial.eval pt (1 - val r) = if !(x r) then 1 else 0 := fun r => by
    rw [map_sub, map_one, hpt r]; cases x r <;> simp
  unfold gadgetIntPoly gadgetIntBit
  split
  · simpa using h1 0
  · simpa using h1 0
  · simpa using hpt 1
  · simpa using hpt 0
  · simpa using h1 0
  · simp only [map_mul, hpt 0, hpt 2]; cases x 0 <;> cases x 2 <;> simp
  · simp only [map_mul, hpt 0, hpt 1]; cases x 0 <;> cases x 1 <;> simp
  · simp only [map_mul, h1 1, h1 2]; cases x 1 <;> cases x 2 <;> simp
  · simp only [map_mul, h1 1, h1 2]; cases x 1 <;> cases x 2 <;> simp
  · simp only [map_mul, h1 0, h1 2]; cases x 0 <;> cases x 2 <;> simp
  · simp only [map_mul, h1 0, h1 1]; cases x 0 <;> cases x 1 <;> simp
  · simp

/-- If `gadgetIntActive d c a b = false`, then `gadgetIntPoly = 0`. -/
theorem gadgetIntPoly_eq_zero_of_not_active {σ R : Type*} [CommRing R]
    (d : ℕ) (c : Bool) (a b : ℕ) (val : Fin 3 → MvPolynomial σ R)
    (h : gadgetIntActive d c a b = false) :
    gadgetIntPoly d c a b val = 0 := by
  unfold gadgetIntPoly
  split <;> simp_all [gadgetIntActive]

/-- On every local gadget `(d, c)` (`1 ≤ d ≤ 3`), every local vertex `r < gadgetSize d c` has at
most `3` active incident edges (its external port if `r < d` plus active internal edges). -/
theorem gadget_active_deg_le_three :
    ∀ (d : Fin 4), 1 ≤ d.1 → ∀ (c : Bool) (r : Fin 4), r.1 < gadgetSize d.1 c →
      (if r.1 < d.1 then 1 else 0) +
      ((List.finRange 4).filter fun s =>
        s.1 < gadgetSize d.1 c ∧
          (if r.1 < s.1 then gadgetIntActive d.1 c r.1 s.1
           else if s.1 < r.1 then gadgetIntActive d.1 c s.1 r.1 else false) = true).length ≤ 3 := by
  decide

/-- On every local gadget `(d, c)` (`1 ≤ d ≤ 3`) and every parity-valid external bit assignment
`x : Fin 3 → Bool`, every local vertex `r < gadgetSize d c` has **exact degree `1`** in the
selected edges (external port `r` if `r < d` plus internal gadget edges). -/
theorem gadget_perfect_matching :
    ∀ (d : Fin 4), 1 ≤ d.1 → ∀ (c : Bool) (x : Fin 3 → Bool),
      (if d.1 = 1 then x 0
       else if d.1 = 2 then x 0 ^^ x 1
       else x 0 ^^ x 1 ^^ x 2) = c →
      ∀ (r : Fin 4), r.1 < gadgetSize d.1 c →
        (if h : r.1 < d.1 then (if x ⟨r.1, by omega⟩ then 1 else 0) else 0) +
        ((List.finRange 4).filter fun s =>
          s.1 < gadgetSize d.1 c ∧
            (if r.1 < s.1 then gadgetIntBit d.1 c r.1 s.1 x
             else if s.1 < r.1 then gadgetIntBit d.1 c s.1 r.1 x else false) = true).length =
               1 := by
  decide

/-- At most `4` internal active edges per gadget. -/
theorem gadget_int_active_count_le_four :
    ∀ (d : Fin 4) (c : Bool),
      ((List.finRange 4).flatMap fun a =>
        (List.finRange 4).filter fun b =>
          a.1 < b.1 ∧ b.1 < gadgetSize d.1 c ∧
            gadgetIntActive d.1 c a.1 b.1 = true).length ≤ 4 := by
  decide

end LocalGadget

/-! ### 4. Packaged gadget embedding into `Fin n` (odd `n ≥ 1000000`) -/

section GadgetEmbedding

universe u

/-- For every commutative ring `R` and every odd `n ≥ 1000000`, there exists a connected simple
degree-`≤ 3` expander embedded via local matching gadgets into `Fin n`, with at most `2 * n` active
edges, isolated constant-`1` matched pairs on leftover vertices, active vertex degree `≤ 3`, linear
`minBalancedCut`, and degree-`≤ 2` gadget polynomials over `R`. -/
theorem exists_count2_gadget_embedding (R : Type u) [CommRing R] {n : ℕ}
    (hn : 1000000 ≤ n) (hodd : Odd n) :
    ∃ (V E : ℕ) (ends : Fin E → Sym2 (Fin V)) (charge : Fin V → Bool)
      (activeEdges fixedOneEdges : Finset (Edge n)) (vertexOwner : Fin n → Option (Fin V))
      (edgePoly : (Fin E → MvPolynomial (Fin E) R) → Edge n → MvPolynomial (Fin E) R),
      (Multigraph.toSimpleGraph ends).Connected ∧
      (n : ℝ) / 600000000000 ≤ (Multigraph.minBalancedCut ends : ℝ) ∧
      (∀ v : Fin V, 1 ≤ #(Multigraph.incidence ends v) ∧ #(Multigraph.incidence ends v) ≤ 3) ∧
      #activeEdges ≤ 2 * n ∧
      Disjoint activeEdges fixedOneEdges ∧
      (∀ u : Fin n, vertexOwner u = none →
        (∃ e ∈ fixedOneEdges, e.incident u = true) ∧
        (∀ e ∈ activeEdges, e.incident u = false) ∧
        (∀ e₁ ∈ fixedOneEdges, ∀ e₂ ∈ fixedOneEdges,
          e₁.incident u = true → e₂.incident u = true → e₁ = e₂)) ∧
      (∀ u : Fin n, ∀ v : Fin V, vertexOwner u = some v →
        (∀ e ∈ fixedOneEdges, e.incident u = false) ∧
        #((activeEdges.filter fun e => e.incident u = true)) ≤ 3) ∧
      (∀ (enc : Fin E → MvPolynomial (Fin E) R) {e : Edge n},
        e ∈ fixedOneEdges → edgePoly enc e = 1) ∧
      (∀ (enc : Fin E → MvPolynomial (Fin E) R) {e : Edge n},
        e ∉ activeEdges → e ∉ fixedOneEdges → edgePoly enc e = 0) ∧
      (∀ (enc : Fin E → MvPolynomial (Fin E) R),
        (∀ e', (enc e').totalDegree ≤ 1) → ∀ e, (edgePoly enc e).totalDegree ≤ 2) ∧
      (∀ (enc : Fin E → MvPolynomial (Fin E) R),
        (∀ e' m, m ∈ (enc e').support → ∀ x ∈ m.support, x = e') →
        ∀ u v, vertexOwner u = some v → ∀ e ∈ activeEdges, e.incident u = true →
          ∀ m ∈ (edgePoly enc e).support, ∀ x ∈ m.support, x ∈ Multigraph.incidence ends v) ∧
      (∀ (enc : Fin E → MvPolynomial (Fin E) R) (pt : Fin E → R) (x : Fin E → Bool),
        (∀ e', MvPolynomial.eval pt (enc e') = if x e' then 1 else 0) →
        ∀ u v, vertexOwner u = some v →
          parityOn (Multigraph.incidence ends v) x = charge v →
          ∃ e₀ ∈ activeEdges, e₀.incident u = true ∧
            MvPolynomial.eval pt (edgePoly enc e₀) = 1 ∧
            ∀ e ∈ activeEdges, e.incident u = true → e ≠ e₀ →
              MvPolynomial.eval pt (edgePoly enc e) = 0) := by
  classical
  let k := (n - 1) / 500
  have hk2 : 2 ≤ k := by omega
  obtain ⟨V, E, ends, hV2, hVhi, hEhi, hdiag, hinj, hdeg, hconn, hmbc⟩ :=
    exists_deg3_expander k hk2
  let χ : Fin V → Bool := fun v => decide (v.1 = 0)
  let inc (v : Fin V) : Finset (Fin E) := Multigraph.incidence ends v
  let portEquiv (v : Fin V) : Fin #(inc v) ≃ inc v := ((inc v).equivFin).symm
  let gSz (v : Fin V) : ℕ := gadgetSize #(inc v) (χ v)
  let GVert := Σ v : Fin V, Fin (gSz v)
  let N_g := Fintype.card GVert
  have hNg_eq : N_g = ∑ v : Fin V, gSz v := by
    simp [N_g, GVert]
  have hNg_le : N_g ≤ 4 * V := by
    rw [hNg_eq]
    calc ∑ v : Fin V, gSz v ≤ ∑ _ : Fin V, 4 := sum_le_sum fun v _ => gadgetSize_le_four _ _
      _ = 4 * V := by simp [mul_comm]
  have hNg_lt : N_g < n := by omega
  have hNg_odd : N_g % 2 = 1 := by
    have hsum_mod : (∑ v : Fin V, gSz v) % 2 = (∑ v : Fin V, (χ v).toNat) % 2 := by
      have hcongr : ∀ S : Finset (Fin V),
          (∑ v ∈ S, gSz v) % 2 = (∑ v ∈ S, (χ v).toNat) % 2 := fun S => by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert v S hv ih =>
          rw [sum_insert hv, sum_insert hv, Nat.add_mod, gadgetSize_mod_two, ih]
          rw [Nat.add_mod ((χ v).toNat)]
          simp
      exact hcongr univ
    rw [hNg_eq, hsum_mod]
    have hv0 : (⟨0, by omega⟩ : Fin V) ∈ (univ : Finset (Fin V)) := mem_univ _
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin V)]
    · simp [χ]
    · intro v _ hv; simp [χ, show v.1 ≠ 0 from fun h => hv (Fin.ext h)]
    · intro h; exact absurd hv0 h
  let eGV : GVert ≃ Fin N_g := Fintype.equivFin GVert
  let emb (p : GVert) : Fin n := Fin.castLE hNg_lt.le (eGV p)
  have hemb_inj : Function.Injective emb := fun p₁ p₂ h => by
    have hv : (emb p₁).1 = (emb p₂).1 := congrArg Fin.val h
    exact eGV.injective (Fin.ext hv)
  -- External edge map `extEdge : Fin E → Edge n`:
  let extVerts (e : Fin E) : GVert × GVert :=
    let p := Quot.out (ends e)
    have hp : ends e = s(p.1, p.2) := (Quot.out_eq (ends e)).symm
    have hab : p.1 ≠ p.2 := fun h => hdiag e (by rw [hp, h]; exact Sym2.mk_isDiag_iff.2 rfl)
    have h1 : e ∈ inc p.1 := (Multigraph.mem_incidence_of_ends_eq hp).2 ⟨Or.inl rfl, hab⟩
    have h2 : e ∈ inc p.2 := (Multigraph.mem_incidence_of_ends_eq hp).2 ⟨Or.inr rfl, hab⟩
    let r1 := (portEquiv p.1).symm ⟨e, h1⟩
    let r2 := (portEquiv p.2).symm ⟨e, h2⟩
    (⟨p.1, ⟨r1.1, lt_of_lt_of_le r1.2 (le_gadgetSize (hdeg p.1).1 (hdeg p.1).2 _)⟩⟩,
     ⟨p.2, ⟨r2.1, lt_of_lt_of_le r2.2 (le_gadgetSize (hdeg p.2).1 (hdeg p.2).2 _)⟩⟩)
  have hextVerts_ne : ∀ e : Fin E, emb (extVerts e).1 ≠ emb (extVerts e).2 := fun e h => by
    have heq := hemb_inj h
    have hp : ends e = s((Quot.out (ends e)).1, (Quot.out (ends e)).2) :=
      (Quot.out_eq (ends e)).symm
    have hab : (Quot.out (ends e)).1 ≠ (Quot.out (ends e)).2 := fun he =>
      hdiag e (by rw [hp, he]; exact Sym2.mk_isDiag_iff.2 rfl)
    exact hab (congrArg Sigma.fst heq)
  let extEdge (e : Fin E) : Edge n := Edge.mkPair (hextVerts_ne e)
  have hextEdge_inj : Function.Injective extEdge := fun e₁ e₂ h => by
    have h1 := Edge.incident_mkPair_left (hextVerts_ne e₁)
    rw [show Edge.mkPair (hextVerts_ne e₁) = extEdge e₁ from rfl, h] at h1
    have hp2 : ends e₂ = s((Quot.out (ends e₂)).1, (Quot.out (ends e₂)).2) :=
      (Quot.out_eq (ends e₂)).symm
    have hab2 : (Quot.out (ends e₂)).1 ≠ (Quot.out (ends e₂)).2 := fun he =>
      hdiag e₂ (by rw [hp2, he]; exact Sym2.mk_isDiag_iff.2 rfl)
    have hp1 : ends e₁ = s((Quot.out (ends e₁)).1, (Quot.out (ends e₁)).2) :=
      (Quot.out_eq (ends e₁)).symm
    have hab1 : (Quot.out (ends e₁)).1 ≠ (Quot.out (ends e₁)).2 := fun he =>
      hdiag e₁ (by rw [hp1, he]; exact Sym2.mk_isDiag_iff.2 rfl)
    have hmem1 : e₁ ∈ inc (Quot.out (ends e₁)).1 :=
      (Multigraph.mem_incidence_of_ends_eq hp1).2 ⟨Or.inl rfl, hab1⟩
    have hport_cast : ∀ {v₁ v₂ : Fin V} (hv : v₁ = v₂) (x : inc v₁) (y : inc v₂),
        x.1 = y.1 → ((portEquiv v₁).symm x).1 = ((portEquiv v₂).symm y).1 := by
      intro v₁ v₂ hv x y hxy; subst hv; rw [Subtype.ext hxy]
    rcases Edge.eq_or_eq_of_incident_mkPair (hextVerts_ne e₂) h1 with hL | hR
    · have heq := hemb_inj hL
      have hfst : (extVerts e₁).1.1 = (extVerts e₂).1.1 := congrArg Sigma.fst heq
      have hsnd : (extVerts e₁).1.2.1 = (extVerts e₂).1.2.1 :=
        congrArg (fun x : GVert => x.2.1) heq
      dsimp only [extVerts] at hfst hsnd
      have hmem2 : e₂ ∈ inc (Quot.out (ends e₁)).1 := by
        rw [hfst]
        exact (Multigraph.mem_incidence_of_ends_eq hp2).2 ⟨Or.inl rfl, hab2⟩
      have hfin : (portEquiv (Quot.out (ends e₁)).1).symm ⟨e₁, hmem1⟩ =
          (portEquiv (Quot.out (ends e₁)).1).symm ⟨e₂, hmem2⟩ := by
        apply Fin.ext
        exact hsnd.trans (hport_cast hfst ⟨e₂, hmem2⟩ _ rfl).symm
      exact congrArg Subtype.val ((portEquiv _).symm.injective hfin)
    · have heq := hemb_inj hR
      have hfst : (extVerts e₁).1.1 = (extVerts e₂).2.1 := congrArg Sigma.fst heq
      have hsnd : (extVerts e₁).1.2.1 = (extVerts e₂).2.2.1 :=
        congrArg (fun x : GVert => x.2.1) heq
      dsimp only [extVerts] at hfst hsnd
      have hmem2 : e₂ ∈ inc (Quot.out (ends e₁)).1 := by
        rw [hfst]
        exact (Multigraph.mem_incidence_of_ends_eq hp2).2 ⟨Or.inr rfl, hab2⟩
      have hfin : (portEquiv (Quot.out (ends e₁)).1).symm ⟨e₁, hmem1⟩ =
          (portEquiv (Quot.out (ends e₁)).1).symm ⟨e₂, hmem2⟩ := by
        apply Fin.ext
        exact hsnd.trans (hport_cast hfst ⟨e₂, hmem2⟩ _ rfl).symm
      exact congrArg Subtype.val ((portEquiv _).symm.injective hfin)
  -- Active edges: external edges + internal gadget edges via a clean per-vertex `Finset`:
  let intPairs (v : Fin V) : Finset (Fin 4 × Fin 4) :=
    (univ : Finset (Fin 4 × Fin 4)).filter fun p =>
      p.1.1 < p.2.1 ∧ p.2.1 < gSz v ∧ gadgetIntActive #(inc v) (χ v) p.1.1 p.2.1 = true
  let mkIntEdge (v : Fin V) (a b : Fin (gSz v)) (hne : a ≠ b) : Edge n :=
    Edge.mkPair (fun h => hne (eq_of_heq (Sigma.mk.inj (hemb_inj h)).2))
  let intEdgeOfPair (v : Fin V) (p : Fin 4 × Fin 4) (hp : p ∈ intPairs v) : Edge n :=
    have hp' := (mem_filter.1 hp).2
    mkIntEdge v ⟨p.1.1, lt_trans hp'.1 hp'.2.1⟩ ⟨p.2.1, hp'.2.1⟩ (fun h => by
      have h1 : p.1.1 < p.2.1 := hp'.1
      have h2 : p.1.1 = p.2.1 := congrArg (fun x : Fin (gSz v) => x.1) h
      omega)
  let intEdgesOf (v : Fin V) : Finset (Edge n) :=
    (intPairs v).attach.image fun ⟨p, hp⟩ => intEdgeOfPair v p hp
  let intEdgesFinset : Finset (Edge n) := (univ : Finset (Fin V)).biUnion intEdgesOf
  let extEdgesFinset : Finset (Edge n) := univ.image extEdge
  let activeEdges : Finset (Edge n) := extEdgesFinset ∪ intEdgesFinset
  -- Leftover isolated pairs `N_g + 2t, N_g + 2t + 1` for `t < (n - N_g) / 2`:
  let numPairs := (n - N_g) / 2
  have h2pairs : N_g + 2 * numPairs = n := by
    obtain ⟨m, rfl⟩ := hodd; omega
  let pairEdge (t : Fin numPairs) : Edge n :=
    ⟨⟨N_g + 2 * t.1, by omega⟩, ⟨N_g + 2 * t.1 + 1, by omega⟩, by simp [Fin.lt_def]⟩
  let fixedOneEdges : Finset (Edge n) := univ.image pairEdge
  let vertexOwner (u : Fin n) : Option (Fin V) :=
    if hu : u.1 < N_g then some (eGV.symm ⟨u.1, hu⟩).1 else none
  have hemb_lt : ∀ p : GVert, (emb p).1 < N_g := fun p => (eGV p).2
  have hemb_symm : ∀ (u : Fin n) (hu : u.1 < N_g), emb (eGV.symm ⟨u.1, hu⟩) = u := fun u hu => by
    apply Fin.ext; simp [emb]
  have hactive_lt : ∀ e ∈ activeEdges, e.fst.1 < N_g ∧ e.snd.1 < N_g := by
    intro e he
    have hpair_lt : ∀ {a b : GVert} (hne : emb a ≠ emb b),
        (Edge.mkPair hne).fst.1 < N_g ∧ (Edge.mkPair hne).snd.1 < N_g := fun {a b} hne => by
      have h1 : (Edge.mkPair hne).incident (Edge.mkPair hne).fst = true := by
        simp [Edge.incident_eq_true_iff]
      have h2 : (Edge.mkPair hne).incident (Edge.mkPair hne).snd = true := by
        simp [Edge.incident_eq_true_iff]
      constructor
      · rcases Edge.eq_or_eq_of_incident_mkPair hne h1 with h | h <;> rw [h] <;> exact hemb_lt _
      · rcases Edge.eq_or_eq_of_incident_mkPair hne h2 with h | h <;> rw [h] <;> exact hemb_lt _
    rcases mem_union.1 he with hExt | hInt
    · obtain ⟨e', _, rfl⟩ := mem_image.1 hExt
      exact hpair_lt (hextVerts_ne e')
    · obtain ⟨v, _, hv⟩ := mem_biUnion.1 hInt
      obtain ⟨⟨p, hp⟩, _, rfl⟩ := mem_image.1 hv
      exact hpair_lt _
  have hdisj_af : Disjoint activeEdges fixedOneEdges := by
    rw [Finset.disjoint_left]
    intro e heA heF
    obtain ⟨t, _, rfl⟩ := mem_image.1 heF
    have hlt := (hactive_lt _ heA).1
    have hge : N_g ≤ (pairEdge t).fst.1 := Nat.le_add_right _ _
    omega
  have hdisj_ei : Disjoint extEdgesFinset intEdgesFinset := by
    rw [Finset.disjoint_left]
    intro e hExt hInt
    obtain ⟨e', _, rfl⟩ := mem_image.1 hExt
    obtain ⟨v, _, hv⟩ := mem_biUnion.1 hInt
    obtain ⟨⟨p, hp⟩, _, heq⟩ := mem_image.1 hv
    have hL := Edge.incident_mkPair_left (hextVerts_ne e')
    have hR := Edge.incident_mkPair_right (hextVerts_ne e')
    rw [show Edge.mkPair (hextVerts_ne e') = extEdge e' from rfl, ← heq] at hL hR
    have hp_eq : ends e' = s((Quot.out (ends e')).1, (Quot.out (ends e')).2) :=
      (Quot.out_eq (ends e')).symm
    have hne_end : (Quot.out (ends e')).1 ≠ (Quot.out (ends e')).2 := fun h =>
      hdiag e' (by rw [hp_eq, h]; exact Sym2.mk_isDiag_iff.2 rfl)
    rcases Edge.eq_or_eq_of_incident_mkPair _ hL with h1 | h1 <;>
      rcases Edge.eq_or_eq_of_incident_mkPair _ hR with h2 | h2
    all_goals
      have hf1 := congrArg Sigma.fst (hemb_inj h1)
      have hf2 := congrArg Sigma.fst (hemb_inj h2)
      exact hne_end (hf1.trans hf2.symm)
  -- Cardinality `#intPairs v ≤ 4`:
  have hintPairs_card : ∀ v : Fin V, #(intPairs v) ≤ 4 := fun v => by
    have hdeg_le : #(inc v) ≤ 3 := (hdeg v).2
    have hle := gadget_int_active_count_le_four ⟨#(inc v), by omega⟩ (χ v)
    have hcard_list : #(intPairs v) = ((List.finRange 4).flatMap fun a =>
        (List.finRange 4).filter fun b =>
          a.1 < b.1 ∧ b.1 < gSz v ∧ gadgetIntActive #(inc v) (χ v) a.1 b.1 = true).length := by
      rw [List.length_flatMap]
      have hS_eq : intPairs v = (univ : Finset (Fin 4)).biUnion fun a =>
          ((univ : Finset (Fin 4)).filter fun b =>
            a.1 < b.1 ∧ b.1 < gSz v ∧ gadgetIntActive #(inc v) (χ v) a.1 b.1 = true).map
            ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩ := by
        ext ⟨a, b⟩
        simp only [intPairs, mem_filter, mem_univ, true_and, mem_biUnion, mem_map]
        exact ⟨fun h => ⟨a, b, h, rfl⟩, fun ⟨_, _, h, heq⟩ => by cases heq; exact h⟩
      rw [hS_eq, card_biUnion]
      · simp only [card_map]
        have hsum_tl : ∑ a : Fin 4,
            #((univ : Finset (Fin 4)).filter fun b =>
              a.1 < b.1 ∧ b.1 < gSz v ∧ gadgetIntActive #(inc v) (χ v) a.1 b.1 = true) =
            ((univ : Finset (Fin 4)).toList.map fun a =>
              #((univ : Finset (Fin 4)).filter fun b =>
                a.1 < b.1 ∧ b.1 < gSz v ∧ gadgetIntActive #(inc v) (χ v) a.1 b.1 = true)).sum := by
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
        rw [hsum_tl]
        have hfr : (univ : Finset (Fin 4)).toList.Perm (List.finRange 4) :=
          (List.perm_ext_iff_of_nodup (nodup_toList _) (List.nodup_finRange 4)).2 fun _ => by simp
        rw [(hfr.map _).sum_eq]
        refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
        have hfr2 : ((univ : Finset (Fin 4)).filter fun b =>
            a.1 < b.1 ∧ b.1 < gSz v ∧ gadgetIntActive #(inc v) (χ v) a.1 b.1 = true).toList.Perm
            ((List.finRange 4).filter fun b =>
              a.1 < b.1 ∧ b.1 < gSz v ∧ gadgetIntActive #(inc v) (χ v) a.1 b.1 = true) :=
          (List.perm_ext_iff_of_nodup (nodup_toList _) ((List.nodup_finRange 4).filter _)).2
            fun _ => by simp
        rw [← length_toList, hfr2.length_eq]
      · intro a₁ _ a₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := mem_map.1 hp1
        obtain ⟨_, _, hEq⟩ := mem_map.1 hp2
        exact hne (Prod.mk.inj hEq).1.symm
    rw [hcard_list]; exact hle
  have hcard_active : #activeEdges ≤ 2 * n := by
    have h1 : #extEdgesFinset ≤ E := card_image_le.trans (by simp)
    have h2 : #intEdgesFinset ≤ 4 * V := by
      refine card_biUnion_le.trans ?_
      calc ∑ v : Fin V, #(intEdgesOf v)
            ≤ ∑ v : Fin V, #(intPairs v) := sum_le_sum fun v _ =>
              card_image_le.trans (by simp)
        _ ≤ ∑ _ : Fin V, 4 := sum_le_sum fun v _ => hintPairs_card v
        _ = 4 * V := by simp [mul_comm]
    have hu : #activeEdges ≤ #extEdgesFinset + #intEdgesFinset :=
      card_union_le extEdgesFinset intEdgesFinset
    omega
  -- Fixed-vertex spec:
  have hfixed_spec : ∀ u : Fin n, vertexOwner u = none →
      (∃ e ∈ fixedOneEdges, e.incident u = true) ∧
      (∀ e ∈ activeEdges, e.incident u = false) ∧
      (∀ e₁ ∈ fixedOneEdges, ∀ e₂ ∈ fixedOneEdges,
        e₁.incident u = true → e₂.incident u = true → e₁ = e₂) := by
    intro u hu
    have hge : N_g ≤ u.1 := by
      by_contra hlt; push Not at hlt; simp [vertexOwner, hlt] at hu
    refine ⟨?_, ?_, ?_⟩
    · let t : Fin numPairs := ⟨(u.1 - N_g) / 2, by omega⟩
      refine ⟨pairEdge t, mem_image_of_mem _ (mem_univ t), ?_⟩
      rw [Edge.incident_eq_true_iff]
      by_cases hpar : (u.1 - N_g) % 2 = 0
      · left; apply Fin.ext; simp only [pairEdge, t]; omega
      · right; apply Fin.ext; simp only [pairEdge, t]; omega
    · intro e he
      rw [Bool.eq_false_iff]; intro hinc
      rcases (Edge.incident_eq_true_iff e u).1 hinc with h1 | h2
      · have := (hactive_lt e he).1; rw [h1] at this; omega
      · have := (hactive_lt e he).2; rw [h2] at this; omega
    · intro e₁ he₁ e₂ he₂ hi₁ hi₂
      obtain ⟨t₁, _, rfl⟩ := mem_image.1 he₁
      obtain ⟨t₂, _, rfl⟩ := mem_image.1 he₂
      have h1 : N_g + 2 * t₁.1 = u.1 ∨ N_g + 2 * t₁.1 + 1 = u.1 := by
        rcases (Edge.incident_eq_true_iff _ u).1 hi₁ with h | h
        · left; exact congrArg Fin.val h
        · right; exact congrArg Fin.val h
      have h2 : N_g + 2 * t₂.1 = u.1 ∨ N_g + 2 * t₂.1 + 1 = u.1 := by
        rcases (Edge.incident_eq_true_iff _ u).1 hi₂ with h | h
        · left; exact congrArg Fin.val h
        · right; exact congrArg Fin.val h
      have ht : t₁ = t₂ := Fin.ext (by omega)
      rw [ht]
  -- Exact characterization of external edges incident to `emb ⟨v, r⟩`:
  have hext_inc_iff : ∀ (v : Fin V) (r : Fin (gSz v)) (e' : Fin E),
      (extEdge e').incident (emb ⟨v, r⟩) = true ↔
        ∃ hr : r.1 < #(inc v), e' = (portEquiv v ⟨r.1, hr⟩).1 := by
    intro v r e'
    constructor
    · intro hinc
      have hp' : ends e' = s((Quot.out (ends e')).1, (Quot.out (ends e')).2) :=
        (Quot.out_eq (ends e')).symm
      have hab' : (Quot.out (ends e')).1 ≠ (Quot.out (ends e')).2 := fun he =>
        hdiag e' (by rw [hp', he]; exact Sym2.mk_isDiag_iff.2 rfl)
      rcases Edge.eq_or_eq_of_incident_mkPair (hextVerts_ne e') hinc with hL | hR
      · have heq := hemb_inj hL
        have hfst : v = (extVerts e').1.1 := congrArg Sigma.fst heq
        have hsnd : r.1 = (extVerts e').1.2.1 := congrArg (fun x : GVert => x.2.1) heq
        dsimp only [extVerts] at hfst hsnd
        have hr : r.1 < #(inc v) := by
          rw [hsnd, hfst]; exact Fin.isLt _
        refine ⟨hr, ?_⟩
        apply Eq.symm
        have hmem' : e' ∈ inc v := by
          rw [hfst]; exact (Multigraph.mem_incidence_of_ends_eq hp').2 ⟨Or.inl rfl, hab'⟩
        have hsub : (⟨r.1, hr⟩ : Fin #(inc v)) = (portEquiv v).symm ⟨e', hmem'⟩ := by
          apply Fin.ext
          change r.1 = ((portEquiv v).symm ⟨e', hmem'⟩).1
          rw [hsnd]
          cases hfst; rfl
        rw [hsub, Equiv.apply_symm_apply]
      · have heq := hemb_inj hR
        have hfst : v = (extVerts e').2.1 := congrArg Sigma.fst heq
        have hsnd : r.1 = (extVerts e').2.2.1 := congrArg (fun x : GVert => x.2.1) heq
        dsimp only [extVerts] at hfst hsnd
        have hr : r.1 < #(inc v) := by
          rw [hsnd, hfst]; exact Fin.isLt _
        refine ⟨hr, ?_⟩
        apply Eq.symm
        have hmem' : e' ∈ inc v := by
          rw [hfst]; exact (Multigraph.mem_incidence_of_ends_eq hp').2 ⟨Or.inr rfl, hab'⟩
        have hsub : (⟨r.1, hr⟩ : Fin #(inc v)) = (portEquiv v).symm ⟨e', hmem'⟩ := by
          apply Fin.ext
          change r.1 = ((portEquiv v).symm ⟨e', hmem'⟩).1
          rw [hsnd]
          cases hfst; rfl
        rw [hsub, Equiv.apply_symm_apply]
    · rintro ⟨hr, rfl⟩
      let e' := (portEquiv v ⟨r.1, hr⟩).1
      have he'_mem : e' ∈ inc v := (portEquiv v ⟨r.1, hr⟩).2
      have hp : ends e' = s((Quot.out (ends e')).1, (Quot.out (ends e')).2) :=
        (Quot.out_eq (ends e')).symm
      have hport_val : ∀ (w : Fin V) (_ : v = w) (hmem : e' ∈ inc w),
          ((portEquiv w).symm ⟨e', hmem⟩).1 = r.1 := by
        rintro _ rfl hmem
        have : (⟨e', hmem⟩ : inc v) = portEquiv v ⟨r.1, hr⟩ := Subtype.ext rfl
        rw [this, Equiv.symm_apply_apply]
      have hheq_fin : ∀ (w : Fin V) (_ : v = w) (a : Fin (gSz w)), r.1 = a.1 → HEq r a := by
        rintro _ rfl a ha; exact heq_of_eq (Fin.ext ha)
      rcases (Multigraph.mem_incidence_of_ends_eq hp).1 he'_mem with ⟨hv1 | hv2, _⟩
      · have hpt : emb ⟨v, r⟩ = emb (extVerts e').1 := by
          congr 1
          dsimp only [extVerts]
          exact Sigma.ext hv1 (hheq_fin _ hv1 _ (hport_val _ hv1 _).symm)
        rw [hpt]; exact Edge.incident_mkPair_left (hextVerts_ne e')
      · have hpt : emb ⟨v, r⟩ = emb (extVerts e').2 := by
          congr 1
          dsimp only [extVerts]
          exact Sigma.ext hv2 (hheq_fin _ hv2 _ (hport_val _ hv2 _).symm)
        rw [hpt]; exact Edge.incident_mkPair_right (hextVerts_ne e')
  -- Exact characterization of internal edges incident to `emb ⟨v, r⟩`:
  have hint_inc_iff : ∀ (v : Fin V) (r : Fin (gSz v)) (e : Edge n),
      e ∈ intEdgesFinset ∧ e.incident (emb ⟨v, r⟩) = true ↔
        ∃ s : Fin (gSz v), ∃ hne : r ≠ s,
          (if r.1 < s.1 then gadgetIntActive #(inc v) (χ v) r.1 s.1
           else gadgetIntActive #(inc v) (χ v) s.1 r.1) = true ∧
          e = mkIntEdge v r s hne := by
    intro v r e
    constructor
    · rintro ⟨hInt, hinc⟩
      obtain ⟨v', _, hv'⟩ := mem_biUnion.1 hInt
      obtain ⟨⟨p, hp⟩, _, rfl⟩ := mem_image.1 hv'
      have hp' := (mem_filter.1 hp).2
      have hmk_l : ∀ (v' : Fin V) (a₁ a₂ b : Fin (gSz v')) (h₁ : a₁ ≠ b) (h₂ : a₂ ≠ b),
          a₁ = a₂ → mkIntEdge v' a₁ b h₁ = mkIntEdge v' a₂ b h₂ := fun _ _ _ _ _ _ h => by
        subst h; rfl
      have hmk_r : ∀ (v' : Fin V) (a b₁ b₂ : Fin (gSz v')) (h₁ : a ≠ b₁) (h₂ : a ≠ b₂),
          b₁ = b₂ → mkIntEdge v' a b₁ h₁ = mkIntEdge v' a b₂ h₂ := fun _ _ _ _ _ _ h => by
        subst h; rfl
      rcases Edge.eq_or_eq_of_incident_mkPair _ hinc with hL | hR
      · have heq := hemb_inj hL
        have hv_eq : v = v' := congrArg Sigma.fst heq
        subst hv_eq
        have hr_eq : r.1 = p.1.1 := congrArg (fun x : GVert => x.2.1) heq
        let s : Fin (gSz v) := ⟨p.2.1, hp'.2.1⟩
        have hlt : r.1 < s.1 := by dsimp [s]; have := hp'.1; omega
        refine ⟨s, fun h => by have := congrArg (fun x : Fin (gSz v) => x.1) h; omega, ?_, ?_⟩
        · rw [hr_eq]; dsimp only [s]; simp only [hp'.1, ↓reduceIte]; exact hp'.2.2
        · dsimp only [intEdgeOfPair, s]
          have h1 : (⟨p.1.1, lt_trans hp'.1 hp'.2.1⟩ : Fin (gSz v)) ≠ ⟨p.2.1, hp'.2.1⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; have := hp'.1; omega
          have h2 : r ≠ ⟨p.2.1, hp'.2.1⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; have := hp'.1; omega
          exact hmk_l v _ r _ h1 h2 (Fin.ext hr_eq.symm)
      · have heq := hemb_inj hR
        have hv_eq : v = v' := congrArg Sigma.fst heq
        subst hv_eq
        have hr_eq : r.1 = p.2.1 := congrArg (fun x : GVert => x.2.1) heq
        let s : Fin (gSz v) := ⟨p.1.1, lt_trans hp'.1 hp'.2.1⟩
        have hnot : ¬ p.2.1 < p.1.1 := by have := hp'.1; omega
        refine ⟨s, fun h => by
            have h1 := congrArg (fun x : Fin (gSz v) => x.1) h
            dsimp only [s] at h1; have := hp'.1; omega, ?_, ?_⟩
        · rw [hr_eq]; dsimp only [s]; simp only [hnot, ↓reduceIte]; exact hp'.2.2
        · dsimp only [intEdgeOfPair, s]
          have h1 : (⟨p.1.1, lt_trans hp'.1 hp'.2.1⟩ : Fin (gSz v)) ≠ ⟨p.2.1, hp'.2.1⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; have := hp'.1; omega
          have h2 : (⟨p.1.1, lt_trans hp'.1 hp'.2.1⟩ : Fin (gSz v)) ≠ r := by
            intro h; have := congrArg Fin.val h; dsimp at this; have := hp'.1; omega
          exact (hmk_r v _ _ r h1 h2 (Fin.ext hr_eq.symm)).trans
            (Edge.mkPair_symm (fun h => h2 (eq_of_heq (Sigma.mk.inj (hemb_inj h)).2)))
    · rintro ⟨s, hne, hact, rfl⟩
      refine ⟨mem_biUnion.2 ⟨v, mem_univ _, ?_⟩, Edge.incident_mkPair_left _⟩
      have hr4 : r.1 < 4 := lt_of_lt_of_le r.2 (gadgetSize_le_four _ _)
      have hs4 : s.1 < 4 := lt_of_lt_of_le s.2 (gadgetSize_le_four _ _)
      by_cases hlt : r.1 < s.1
      · simp only [hlt, ↓reduceIte] at hact
        let p : Fin 4 × Fin 4 := (⟨r.1, hr4⟩, ⟨s.1, hs4⟩)
        have hp : p ∈ intPairs v := mem_filter.2 ⟨mem_univ _, hlt, s.2, hact⟩
        refine mem_image.2 ⟨⟨p, hp⟩, mem_attach _ _, rfl⟩
      · simp only [hlt, ↓reduceIte] at hact
        have hgt : s.1 < r.1 := by have : r.1 ≠ s.1 := fun h => hne (Fin.ext h); omega
        let p : Fin 4 × Fin 4 := (⟨s.1, hs4⟩, ⟨r.1, hr4⟩)
        have hp : p ∈ intPairs v := mem_filter.2 ⟨mem_univ _, hgt, r.2, hact⟩
        refine mem_image.2 ⟨⟨p, hp⟩, mem_attach _ _, ?_⟩
        exact Edge.mkPair_symm _
  -- Active-vertex spec (degree ≤ 3):
  have hactive_spec : ∀ u : Fin n, ∀ v : Fin V, vertexOwner u = some v →
      (∀ e ∈ fixedOneEdges, e.incident u = false) ∧
      #(activeEdges.filter fun e => e.incident u = true) ≤ 3 := by
    intro u v huv
    have hu : u.1 < N_g := by
      by_contra h; simp [vertexOwner, h] at huv
    simp only [vertexOwner, hu, ↓reduceDIte, Option.some.injEq] at huv
    let p := eGV.symm ⟨u.1, hu⟩
    have hp1 : p.1 = v := huv
    have hu_eq : u = emb p := (hemb_symm u hu).symm
    let r : Fin (gSz v) := hp1 ▸ p.2
    have hpeq : p = ⟨v, r⟩ := Sigma.ext hp1 (by cases hp1; rfl)
    rw [hu_eq, hpeq]
    refine ⟨fun e he => ?_, ?_⟩
    · obtain ⟨t, _, rfl⟩ := mem_image.1 he
      rw [Bool.eq_false_iff]; intro hinc
      have hlt := hemb_lt ⟨v, r⟩
      rcases (Edge.incident_eq_true_iff _ _).1 hinc with h | h <;>
        (have := congrArg Fin.val h; dsimp only [pairEdge] at this; omega)
    · have hsplit : activeEdges.filter (fun e => e.incident (emb ⟨v, r⟩) = true) =
          extEdgesFinset.filter (fun e => e.incident (emb ⟨v, r⟩) = true) ∪
          intEdgesFinset.filter (fun e => e.incident (emb ⟨v, r⟩) = true) := by
        ext e; simp [activeEdges]; tauto
      rw [hsplit]
      have h1 : #(extEdgesFinset.filter fun e => e.incident (emb ⟨v, r⟩) = true) ≤
          if r.1 < #(inc v) then 1 else 0 := by
        by_cases hr : r.1 < #(inc v)
        · simp only [hr, ↓reduceIte]
          have hsub : extEdgesFinset.filter (fun e => e.incident (emb ⟨v, r⟩) = true) ⊆
              {extEdge (portEquiv v ⟨r.1, hr⟩).1} := by
            intro e he
            obtain ⟨hExt, hinc⟩ := mem_filter.1 he
            obtain ⟨e', _, rfl⟩ := mem_image.1 hExt
            obtain ⟨_, he'⟩ := (hext_inc_iff v r e').1 hinc
            simp [he']
          exact (card_le_card hsub).trans (by simp)
        · simp only [hr, ↓reduceIte]
          have hemp : extEdgesFinset.filter (fun e => e.incident (emb ⟨v, r⟩) = true) = ∅ := by
            ext e; simp only [mem_filter, notMem_empty, iff_false, not_and]
            intro hExt hinc
            obtain ⟨e', _, rfl⟩ := mem_image.1 hExt
            exact hr ((hext_inc_iff v r e').1 hinc).1
          rw [hemp]; simp
      let S_int : Finset (Fin 4) := (univ : Finset (Fin 4)).filter fun s =>
        s.1 < gSz v ∧
          (if r.1 < s.1 then gadgetIntActive #(inc v) (χ v) r.1 s.1
           else if s.1 < r.1 then gadgetIntActive #(inc v) (χ v) s.1 r.1 else false) = true
      have h2 : #(intEdgesFinset.filter fun e => e.incident (emb ⟨v, r⟩) = true) ≤ #S_int := by
        have hsub : intEdgesFinset.filter (fun e => e.incident (emb ⟨v, r⟩) = true) ⊆
            S_int.attach.image fun ⟨s, hs⟩ =>
              let hs' := (mem_filter.1 hs).2
              mkIntEdge v r ⟨s.1, hs'.1⟩ (fun h => by
                have hsr : r.1 = s.1 := congrArg Fin.val h
                have := hs'.2; rw [hsr] at this; simp at this) := by
          intro e he
          obtain ⟨s, hne, hact, rfl⟩ := (hint_inc_iff v r e).1 (mem_filter.1 he)
          have hs4 : s.1 < 4 := lt_of_lt_of_le s.2 (gadgetSize_le_four _ _)
          have hs_mem : (⟨s.1, hs4⟩ : Fin 4) ∈ S_int := by
            refine mem_filter.2 ⟨mem_univ _, s.2, ?_⟩
            by_cases hlt : r.1 < s.1
            · simp only [hlt, ↓reduceIte] at hact ⊢; exact hact
            · have hgt : s.1 < r.1 := by have : r.1 ≠ s.1 := fun h => hne (Fin.ext h); omega
              simp only [hlt, hgt, ↓reduceIte] at hact ⊢; exact hact
          exact mem_image.2 ⟨⟨⟨s.1, hs4⟩, hs_mem⟩, mem_attach _ _, rfl⟩
        exact (card_le_card hsub).trans (card_image_le.trans (by simp))
      have hSint_eq : #S_int = ((List.finRange 4).filter fun s =>
          s.1 < gSz v ∧
            (if r.1 < s.1 then gadgetIntActive #(inc v) (χ v) r.1 s.1
             else if s.1 < r.1 then gadgetIntActive #(inc v) (χ v) s.1 r.1 else false) =
               true).length := by
        have hfr : S_int.toList.Perm ((List.finRange 4).filter fun s =>
            s.1 < gSz v ∧
              (if r.1 < s.1 then gadgetIntActive #(inc v) (χ v) r.1 s.1
               else if s.1 < r.1 then gadgetIntActive #(inc v) (χ v) s.1 r.1 else false) = true) :=
          (List.perm_ext_iff_of_nodup (nodup_toList _) ((List.nodup_finRange 4).filter _)).2
            fun _ => by simp [S_int]
        rw [← length_toList, hfr.length_eq]
      have hdeg_le : #(inc v) ≤ 3 := (hdeg v).2
      have hdeg3 := gadget_active_deg_le_three ⟨#(inc v), by omega⟩
        (hdeg v).1 (χ v) ⟨r.1, lt_of_lt_of_le r.2 (gadgetSize_le_four _ _)⟩ r.2
      have hdeg3' : (if r.1 < #(inc v) then 1 else 0) + #S_int ≤ 3 := by
        rw [hSint_eq]; exact hdeg3
      have hu_le := card_union_le
        (extEdgesFinset.filter fun e => e.incident (emb ⟨v, r⟩) = true)
        (intEdgesFinset.filter fun e => e.incident (emb ⟨v, r⟩) = true)
      omega
  -- Define `edgePoly`:
  let edgePoly : (Fin E → MvPolynomial (Fin E) R) →
      Edge n → MvPolynomial (Fin E) R := fun enc e =>
    if e ∈ fixedOneEdges then 1
    else if h : ∃ e' : Fin E, extEdge e' = e then enc h.choose
    else if hlt : e.fst.1 < N_g ∧ e.snd.1 < N_g then
      let p₁ := eGV.symm ⟨e.fst.1, hlt.1⟩
      let p₂ := eGV.symm ⟨e.snd.1, hlt.2⟩
      if p₁.1 = p₂.1 then
        let v := p₁.1
        let a := min p₁.2.1 p₂.2.1
        let b := max p₁.2.1 p₂.2.1
        let val : Fin 3 → MvPolynomial (Fin E) R := fun t =>
          if ht : t.1 < #(inc v) then enc (portEquiv v ⟨t.1, ht⟩).1 else 0
        gadgetIntPoly #(inc v) (χ v) a b val
      else 0
    else 0
  have hedgePoly_ext : ∀ (enc : Fin E → MvPolynomial (Fin E) R)
      (e' : Fin E), edgePoly enc (extEdge e') = enc e' := by
    intro enc e'
    have hnotF : extEdge e' ∉ fixedOneEdges :=
      Finset.disjoint_left.1 hdisj_af (mem_union_left _ (mem_image_of_mem _ (mem_univ e')))
    have hex : ∃ x : Fin E, extEdge x = extEdge e' := ⟨e', rfl⟩
    simp only [edgePoly, hnotF, ↓reduceIte, hex, ↓reduceDIte]
    exact congrArg enc (hextEdge_inj hex.choose_spec)
  have hedgePoly_int : ∀ (enc : Fin E → MvPolynomial (Fin E) R)
      (v : Fin V) (r s : Fin (gSz v)) (hne : r ≠ s)
      (hact : (if r.1 < s.1 then gadgetIntActive #(inc v) (χ v) r.1 s.1
        else gadgetIntActive #(inc v) (χ v) s.1 r.1) = true),
      edgePoly enc (mkIntEdge v r s hne) =
        gadgetIntPoly #(inc v) (χ v) (min r.1 s.1) (max r.1 s.1)
          (fun t => if ht : t.1 < #(inc v) then enc (portEquiv v ⟨t.1, ht⟩).1 else 0) := by
    intro enc v r s hne hact
    let e := mkIntEdge v r s hne
    have heInt : e ∈ intEdgesFinset := ((hint_inc_iff v r e).2 ⟨s, hne, hact, rfl⟩).1
    have hnotF : e ∉ fixedOneEdges := Finset.disjoint_left.1 hdisj_af (mem_union_right _ heInt)
    have hnotE : ¬ ∃ e' : Fin E, extEdge e' = e := fun ⟨e', he'⟩ =>
      Finset.disjoint_right.1 hdisj_ei heInt (he' ▸ mem_image_of_mem _ (mem_univ e'))
    have hlt : e.fst.1 < N_g ∧ e.snd.1 < N_g := hactive_lt e (mem_union_right _ heInt)
    have hpair_ends : (eGV.symm ⟨e.fst.1, hlt.1⟩ = ⟨v, r⟩ ∧ eGV.symm ⟨e.snd.1, hlt.2⟩ = ⟨v, s⟩) ∨
        (eGV.symm ⟨e.fst.1, hlt.1⟩ = ⟨v, s⟩ ∧ eGV.symm ⟨e.snd.1, hlt.2⟩ = ⟨v, r⟩) := by
      have hf : e.incident e.fst = true := by simp [Edge.incident_eq_true_iff]
      have hs : e.incident e.snd = true := by simp [Edge.incident_eq_true_iff]
      have hne_fs : e.fst ≠ e.snd := ne_of_lt e.lt
      rcases Edge.eq_or_eq_of_incident_mkPair _ hf with h1 | h1 <;>
        rcases Edge.eq_or_eq_of_incident_mkPair _ hs with h2 | h2
      · exact absurd (h1.trans h2.symm) hne_fs
      · left; exact ⟨hemb_inj ((hemb_symm _ hlt.1).trans h1),
          hemb_inj ((hemb_symm _ hlt.2).trans h2)⟩
      · right; exact ⟨hemb_inj ((hemb_symm _ hlt.1).trans h1),
          hemb_inj ((hemb_symm _ hlt.2).trans h2)⟩
      · exact absurd (h1.trans h2.symm) hne_fs
    change (if e ∈ fixedOneEdges then 1
      else if h : ∃ e' : Fin E, extEdge e' = e then enc h.choose
      else if hlt' : e.fst.1 < N_g ∧ e.snd.1 < N_g then
        let p₁ := eGV.symm ⟨e.fst.1, hlt'.1⟩
        let p₂ := eGV.symm ⟨e.snd.1, hlt'.2⟩
        if p₁.1 = p₂.1 then
          gadgetIntPoly #(inc p₁.1) (χ p₁.1) (min p₁.2.1 p₂.2.1) (max p₁.2.1 p₂.2.1)
            (fun t => if ht : t.1 < #(inc p₁.1) then enc (portEquiv p₁.1 ⟨t.1, ht⟩).1 else 0)
        else 0
      else 0) = _
    simp only [hnotF, ↓reduceIte, hnotE, ↓reduceDIte, hlt, and_self]
    rcases hpair_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; simp only [↓reduceIte]
    · rw [h1, h2]; simp only [↓reduceIte]; rw [min_comm s.1 r.1, max_comm s.1 r.1]
  have hedgePoly_zero : ∀ (enc : Fin E → MvPolynomial (Fin E) R)
      {e : Edge n}, e ∉ activeEdges → e ∉ fixedOneEdges → edgePoly enc e = 0 := by
    intro enc e hnotA hnotF
    have hnotE : ¬ ∃ e' : Fin E, extEdge e' = e := fun ⟨e', he'⟩ =>
      hnotA (mem_union_left _ (he' ▸ mem_image_of_mem _ (mem_univ e')))
    simp only [edgePoly, hnotF, ↓reduceIte, hnotE, ↓reduceDIte]
    split_ifs with hlt heq
    · generalize hp1_eq : eGV.symm ⟨e.fst.1, hlt.1⟩ = p₁ at heq ⊢
      generalize hp2_eq : eGV.symm ⟨e.snd.1, hlt.2⟩ = p₂ at heq ⊢
      rcases p₁ with ⟨v₁, r⟩
      rcases p₂ with ⟨v₂, s⟩
      dsimp only at heq
      subst heq
      have h1 : emb ⟨v₁, r⟩ = e.fst := by rw [← hp1_eq]; exact hemb_symm e.fst hlt.1
      have h2 : emb ⟨v₁, s⟩ = e.snd := by rw [← hp2_eq]; exact hemb_symm e.snd hlt.2
      have hrs_ne : r ≠ s := fun h => by
        subst h
        have hlt_e := e.lt
        rw [← h1, ← h2] at hlt_e
        exact lt_irrefl _ hlt_e
      refine gadgetIntPoly_eq_zero_of_not_active _ _ _ _ _ ?_
      rw [Bool.eq_false_iff]; intro hact
      apply hnotA
      refine mem_union_right _ ?_
      have hact' : (if r.1 < s.1 then gadgetIntActive #(inc v₁) (χ v₁) r.1 s.1
          else gadgetIntActive #(inc v₁) (χ v₁) s.1 r.1) = true := by
        by_cases hlt' : r.1 < s.1
        · simp only [hlt', ↓reduceIte]; rwa [min_eq_left hlt'.le, max_eq_right hlt'.le] at hact
        · simp only [hlt', ↓reduceIte]
          rwa [min_eq_right (le_of_not_gt hlt'), max_eq_left (le_of_not_gt hlt')] at hact
      have he_eq : e = mkIntEdge v₁ r s hrs_ne := by
        let e' := mkIntEdge v₁ r s hrs_ne
        have hL : e'.incident e.fst = true := h1 ▸ Edge.incident_mkPair_left _
        have hR : e'.incident e.snd = true := h2 ▸ Edge.incident_mkPair_right _
        rcases (Edge.incident_eq_true_iff e' e.fst).1 hL with hff | hsf <;>
          rcases (Edge.incident_eq_true_iff e' e.snd).1 hR with hfs | hss
        · exact absurd (hff.symm.trans hfs) (ne_of_lt e.lt)
        · exact Edge.ext hff.symm hss.symm
        · have h1lt := e.lt
          have h2lt := e'.lt
          rw [← hsf, ← hfs] at h1lt
          exact absurd (lt_trans h1lt h2lt) (lt_irrefl _)
        · exact absurd (hsf.symm.trans hss) (ne_of_lt e.lt)
      exact ((hint_inc_iff v₁ r e).2 ⟨s, hrs_ne, hact', he_eq⟩).1
    · rfl
    · rfl
  refine ⟨V, E, ends, χ, activeEdges, fixedOneEdges, vertexOwner, edgePoly,
    hconn, ?_, hdeg, hcard_active, hdisj_af, hfixed_spec, hactive_spec,
    ?_, hedgePoly_zero, ?_, ?_, ?_⟩
  · -- `n / 600000000000 ≤ minBalancedCut ends`:
    have hk_ge : (n : ℝ) / 600 ≤ (k : ℝ) := by
      have hnat : n ≤ 600 * k := by omega
      have hnatR : (n : ℝ) ≤ 600 * (k : ℝ) := by exact_mod_cast hnat
      linarith
    linarith
  · -- `edgePoly_fixedOne`:
    intro enc e he; simp [edgePoly, he]
  · -- `totalDegree_edgePoly_le`:
    intro enc henc e
    simp only [edgePoly]
    split_ifs with hF hE hlt heq
    · rw [totalDegree_one]; omega
    · exact (henc _).trans (by omega)
    · refine totalDegree_gadgetIntPoly_le _ _ _ _ _ fun t => ?_
      split_ifs
      · exact henc _
      · simp
    · simp
    · simp
  · -- `edgePoly_vars`:
    intro enc henc u v huv e heA hinc m hm x hx
    have hu : u.1 < N_g := by by_contra h; simp [vertexOwner, h] at huv
    simp only [vertexOwner, hu, ↓reduceDIte, Option.some.injEq] at huv
    let p := eGV.symm ⟨u.1, hu⟩
    let r : Fin (gSz v) := huv ▸ p.2
    have hu_eq : u = emb ⟨v, r⟩ := by
      rw [show (⟨v, r⟩ : GVert) = p from Sigma.ext huv.symm (by cases huv; rfl)]
      exact (hemb_symm u hu).symm
    rw [hu_eq] at hinc
    rcases mem_union.1 heA with hExt | hInt
    · obtain ⟨e', _, rfl⟩ := mem_image.1 hExt
      obtain ⟨hr, rfl⟩ := (hext_inc_iff v r e').1 hinc
      rw [hedgePoly_ext] at hm
      rw [henc _ m hm x hx]
      exact (portEquiv v ⟨r.1, hr⟩).2
    · obtain ⟨s, hne, hact, rfl⟩ := (hint_inc_iff v r e).1 ⟨hInt, hinc⟩
      rw [hedgePoly_int enc v r s hne hact] at hm
      have hval_vars : ∀ (t : Fin 3) (m' : Fin E →₀ ℕ),
          m' ∈ (if ht : t.1 < #(inc v) then enc (portEquiv v ⟨t.1, ht⟩).1 else 0).support →
          ∀ y ∈ m'.support, y ∈ inc v := fun t m' hm' y hy => by
        split_ifs at hm' with ht
        · rw [henc _ m' hm' y hy]; exact (portEquiv v ⟨t.1, ht⟩).2
        · simp at hm'
      have h1m : ∀ (t : Fin 3) (m' : Fin E →₀ ℕ),
          m' ∈ (1 - (if ht : t.1 < #(inc v) then enc (portEquiv v ⟨t.1, ht⟩).1 else 0)).support →
          ∀ y ∈ m'.support, y ∈ inc v := fun t m' hm' y hy => by
        rw [sub_eq_add_neg] at hm'
        rcases mem_union.1 (support_add hm') with h1 | h2
        · have hm0 : m' = 0 := mem_singleton.1 (support_monomial_subset h1)
          subst hm0; simp at hy
        · rw [support_neg] at h2
          exact hval_vars t m' h2 y hy
      have hmul_vars : ∀ (P₁ P₂ : MvPolynomial (Fin E) R),
          (∀ m' ∈ P₁.support, ∀ y ∈ m'.support, y ∈ inc v) →
          (∀ m' ∈ P₂.support, ∀ y ∈ m'.support, y ∈ inc v) →
          ∀ m' ∈ (P₁ * P₂).support, ∀ y ∈ m'.support, y ∈ inc v := fun P₁ P₂ h1 h2 m' hm' y hy => by
        obtain ⟨a, ha, b, hb, hab⟩ := mem_add.1 (support_mul P₁ P₂ hm')
        rw [← hab] at hy
        rcases mem_union.1 (Finsupp.support_add hy) with hya | hyb
        · exact h1 a ha y hya
        · exact h2 b hb y hyb
      unfold gadgetIntPoly at hm
      split at hm
      · exact h1m 0 m hm x hx
      · exact h1m 0 m hm x hx
      · exact hval_vars 1 m hm x hx
      · exact hval_vars 0 m hm x hx
      · exact h1m 0 m hm x hx
      · exact hmul_vars _ _ (hval_vars 0) (hval_vars 2) m hm x hx
      · exact hmul_vars _ _ (hval_vars 0) (hval_vars 1) m hm x hx
      · exact hmul_vars _ _ (h1m 1) (h1m 2) m hm x hx
      · exact hmul_vars _ _ (h1m 1) (h1m 2) m hm x hx
      · exact hmul_vars _ _ (h1m 0) (h1m 2) m hm x hx
      · exact hmul_vars _ _ (h1m 0) (h1m 1) m hm x hx
      · simp at hm
  · -- `edgePoly_eval_match`:
    intro enc pt x hpt u v huv hpar
    have hu : u.1 < N_g := by by_contra h; simp [vertexOwner, h] at huv
    simp only [vertexOwner, hu, ↓reduceDIte, Option.some.injEq] at huv
    let p := eGV.symm ⟨u.1, hu⟩
    let r : Fin (gSz v) := huv ▸ p.2
    have hu_eq : u = emb ⟨v, r⟩ := by
      rw [show (⟨v, r⟩ : GVert) = p from Sigma.ext huv.symm (by cases huv; rfl)]
      exact (hemb_symm u hu).symm
    rw [hu_eq]
    let xLoc : Fin 3 → Bool := fun t =>
      if ht : t.1 < #(inc v) then x (portEquiv v ⟨t.1, ht⟩).1 else false
    have hval_pt : ∀ t : Fin 3,
        MvPolynomial.eval pt
          (if ht : t.1 < #(inc v) then enc (portEquiv v ⟨t.1, ht⟩).1 else 0) =
          if xLoc t then 1 else 0 := fun t => by
      by_cases ht : t.1 < #(inc v)
      · simp only [xLoc, ht, ↓reduceDIte]
        exact hpt _
      · simp only [xLoc, ht, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, map_zero]
    have hpar_loc : (if #(inc v) = 1 then xLoc 0
        else if #(inc v) = 2 then xLoc 0 ^^ xLoc 1
        else xLoc 0 ^^ xLoc 1 ^^ xLoc 2) = χ v := by
      rw [← hpar]
      change _ = parityOn (inc v) x
      have hinc_eq : inc v = univ.image (fun t : Fin #(inc v) => (portEquiv v t).1) := by
        ext e'
        simp only [mem_image, mem_univ, true_and]
        exact ⟨fun h => ⟨(portEquiv v).symm ⟨e', h⟩, by simp⟩,
          fun ⟨t, ht⟩ => ht ▸ (portEquiv v t).2⟩
      have hinj_p : Function.Injective (fun t : Fin #(inc v) => (portEquiv v t).1) :=
        fun t₁ t₂ h => (portEquiv v).injective (Subtype.ext h)
      have hd1 : 1 ≤ #(inc v) := (hdeg v).1
      have hd3 : #(inc v) ≤ 3 := (hdeg v).2
      have hcases : #(inc v) = 1 ∨ #(inc v) = 2 ∨ #(inc v) = 3 := by omega
      rcases hcases with hd | hd | hd
      · have h0 : 0 < #(inc v) := by omega
        let e0 := (portEquiv v ⟨0, h0⟩).1
        have hS : inc v = {e0} := by
          rw [hinc_eq]; ext e'; simp only [mem_image, mem_univ, true_and, mem_singleton]
          constructor
          · rintro ⟨t, rfl⟩
            have ht0 : t = ⟨0, h0⟩ := Fin.ext (by have := t.2; omega)
            rw [ht0]
          · intro h; exact ⟨⟨0, h0⟩, h.symm⟩
        simp only [hd, ↓reduceIte]
        rw [hS, parityOn_singleton]
        simp [xLoc, h0, e0]
      · have h0 : 0 < #(inc v) := by omega
        have h1 : 1 < #(inc v) := by omega
        let e0 := (portEquiv v ⟨0, h0⟩).1
        let e1 := (portEquiv v ⟨1, h1⟩).1
        have hne01 : e0 ≠ e1 := fun h => by
          have := congrArg Fin.val (hinj_p h); simp at this
        have hS : inc v = {e0, e1} := by
          rw [hinc_eq]; ext e'
          simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro ⟨t, rfl⟩
            have ht : t.1 = 0 ∨ t.1 = 1 := by have := t.2; omega
            rcases ht with ht0 | ht1
            · left; exact congrArg (fun idx => (portEquiv v idx).1) (Fin.ext ht0)
            · right; exact congrArg (fun idx => (portEquiv v idx).1) (Fin.ext ht1)
          · rintro (rfl | rfl)
            · exact ⟨⟨0, h0⟩, rfl⟩
            · exact ⟨⟨1, h1⟩, rfl⟩
        simp only [hd, OfNat.ofNat_ne_one, ↓reduceIte]
        rw [hS, parityOn_insert (by simp [hne01]), parityOn_singleton]
        simp [xLoc, h0, h1, e0, e1]
      · have h0 : 0 < #(inc v) := by omega
        have h1 : 1 < #(inc v) := by omega
        have h2 : 2 < #(inc v) := by omega
        let e0 := (portEquiv v ⟨0, h0⟩).1
        let e1 := (portEquiv v ⟨1, h1⟩).1
        let e2 := (portEquiv v ⟨2, h2⟩).1
        have hne01 : e0 ≠ e1 := fun h => by have := congrArg Fin.val (hinj_p h); simp at this
        have hne02 : e0 ≠ e2 := fun h => by have := congrArg Fin.val (hinj_p h); simp at this
        have hne12 : e1 ≠ e2 := fun h => by have := congrArg Fin.val (hinj_p h); simp at this
        have hS : inc v = {e0, e1, e2} := by
          rw [hinc_eq]; ext e'
          simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro ⟨t, rfl⟩
            have ht : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 := by have := t.2; omega
            rcases ht with ht0 | ht1 | ht2
            · left; exact congrArg (fun idx => (portEquiv v idx).1) (Fin.ext ht0)
            · right; left; exact congrArg (fun idx => (portEquiv v idx).1) (Fin.ext ht1)
            · right; right; exact congrArg (fun idx => (portEquiv v idx).1) (Fin.ext ht2)
          · rintro (rfl | rfl | rfl)
            · exact ⟨⟨0, h0⟩, rfl⟩
            · exact ⟨⟨1, h1⟩, rfl⟩
            · exact ⟨⟨2, h2⟩, rfl⟩
        simp only [hd, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
        rw [hS, parityOn_insert (by simp [hne01, hne02]),
          parityOn_insert (by simp [hne12]), parityOn_singleton]
        have hx0 : xLoc 0 = x e0 := by simp [xLoc, h0, e0]
        have hx1 : xLoc 1 = x e1 := by simp [xLoc, h1, e1]
        have hx2 : xLoc 2 = x e2 := by simp [xLoc, h2, e2]
        rw [hx0, hx1, hx2]
        cases x e0 <;> cases x e1 <;> cases x e2 <;> rfl
    have hdeg_le' : #(inc v) ≤ 3 := (hdeg v).2
    have hmatch := gadget_perfect_matching ⟨#(inc v), by omega⟩
      (hdeg v).1 (χ v) xLoc hpar_loc ⟨r.1, lt_of_lt_of_le r.2 (gadgetSize_le_four _ _)⟩ r.2
    dsimp only at hmatch
    let intList := (List.finRange 4).filter fun s =>
      s.1 < gSz v ∧
        (if r.1 < s.1 then gadgetIntBit #(inc v) (χ v) r.1 s.1 xLoc
         else if s.1 < r.1 then gadgetIntBit #(inc v) (χ v) s.1 r.1 xLoc else false) = true
    have hbit_active : ∀ a b, gadgetIntBit #(inc v) (χ v) a b xLoc = true →
        gadgetIntActive #(inc v) (χ v) a b = true := fun a b hb => by
      by_contra hnot
      have h0 : gadgetIntActive #(inc v) (χ v) a b = false := Bool.eq_false_iff.2 hnot
      have hp0 := gadgetIntPoly_eq_zero_of_not_active #(inc v) (χ v) a b
        (fun t => if ht : t.1 < #(inc v) then (X (portEquiv v ⟨t.1,
          ht⟩).1 : MvPolynomial (Fin E) ℤ) else 0) h0
      have hev := eval_gadgetIntPoly #(inc v) (χ v) a b
        (fun t => if ht : t.1 < #(inc v) then (X (portEquiv v ⟨t.1,
          ht⟩).1 : MvPolynomial (Fin E) ℤ) else 0)
        (fun e' => if x e' then 1 else 0) xLoc (fun t => by
          by_cases ht : t.1 < #(inc v)
          · simp [xLoc, ht]
          · simp [xLoc, ht])
      rw [hp0, map_zero, hb] at hev
      simp at hev
    -- Case split on whether the external edge or a unique internal edge is the `1`:
    by_cases hext1 : ∃ hr : r.1 < #(inc v), xLoc ⟨r.1, by omega⟩ = true
    · obtain ⟨hr, hx1⟩ := hext1
      have hlen0 : intList.length = 0 := by
        have hm' : (if h : r.1 < #(inc v) then
            (if xLoc ⟨r.1, by omega⟩ then 1 else 0) else 0) + intList.length = 1 := hmatch
        simp only [hr, ↓reduceDIte, hx1, ↓reduceIte] at hm'
        omega
      have hnil : intList = [] := List.eq_nil_of_length_eq_zero hlen0
      let e₀ := extEdge (portEquiv v ⟨r.1, hr⟩).1
      refine ⟨e₀, mem_union_left _ (mem_image_of_mem _ (mem_univ _)),
        (hext_inc_iff v r _).2 ⟨hr, rfl⟩, ?_, ?_⟩
      · rw [hedgePoly_ext, hpt]
        have : x (portEquiv v ⟨r.1, hr⟩).1 = true := by
          simpa [xLoc, hr] using hx1
        simp [this]
      · intro e heA hinc hne
        rcases mem_union.1 heA with hExt | hInt
        · obtain ⟨e', _, rfl⟩ := mem_image.1 hExt
          obtain ⟨_, rfl⟩ := (hext_inc_iff v r e').1 hinc
          exact absurd rfl hne
        · obtain ⟨s, hne_rs, hact, rfl⟩ := (hint_inc_iff v r e).1 ⟨hInt, hinc⟩
          rw [hedgePoly_int enc v r s hne_rs hact, eval_gadgetIntPoly _ _ _ _ _ pt xLoc hval_pt]
          have hbit_f : gadgetIntBit #(inc v) (χ v) (min r.1 s.1) (max r.1 s.1) xLoc = false := by
            rw [Bool.eq_false_iff]; intro hbt
            have hs4 : s.1 < 4 := lt_of_lt_of_le s.2 (gadgetSize_le_four _ _)
            have hmem : (⟨s.1, hs4⟩ : Fin 4) ∈ intList := by
              simp only [intList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
              refine ⟨s.2, ?_⟩
              by_cases hlt : r.1 < s.1
              · simp only [hlt, ↓reduceIte]; rwa [min_eq_left hlt.le, max_eq_right hlt.le] at hbt
              · have hgt : s.1 < r.1 := by have : r.1 ≠ s.1 := fun h => hne_rs (Fin.ext h); omega
                simp only [hlt, hgt, ↓reduceIte]
                rwa [min_eq_right hgt.le, max_eq_left hgt.le] at hbt
            rw [hnil] at hmem; cases hmem
          simp [hbit_f]
    · push Not at hext1
      have hterm0 : (if h : r.1 < #(inc v) then
          (if xLoc ⟨r.1, by omega⟩ then 1 else 0) else 0) = 0 := by
        split_ifs with hr hx
        · exact absurd hx (hext1 hr)
        · rfl
        · rfl
      have hlen1 : intList.length = 1 := by
        dsimp only [intList] at *; linarith [hmatch, hterm0]
      obtain ⟨s0, hs0_eq⟩ := List.length_eq_one_iff.1 hlen1
      have hs0_mem : s0 ∈ intList := by rw [hs0_eq]; exact List.mem_cons_self
      have hs0_spec : s0.1 < gSz v ∧
          (if r.1 < s0.1 then gadgetIntBit #(inc v) (χ v) r.1 s0.1 xLoc
           else if s0.1 < r.1 then gadgetIntBit #(inc v) (χ v) s0.1 r.1 xLoc else false) = true :=
        of_decide_eq_true (List.mem_filter.1 hs0_mem).2
      have hs0_ne : r ≠ ⟨s0.1, hs0_spec.1⟩ := fun h => by
        have hEq : r.1 = s0.1 := congrArg Fin.val h
        have := hs0_spec.2; rw [hEq] at this; simp at this
      have hs0_bit : gadgetIntBit #(inc v) (χ v) (min r.1 s0.1) (max r.1 s0.1) xLoc = true := by
        have h := hs0_spec.2
        by_cases hlt : r.1 < s0.1
        · simp only [hlt, ↓reduceIte] at h; rwa [min_eq_left hlt.le, max_eq_right hlt.le]
        · have hgt : s0.1 < r.1 := by
            have : r.1 ≠ s0.1 := fun h => hs0_ne (Fin.ext h); omega
          simp only [hlt, hgt, ↓reduceIte] at h; rwa [min_eq_right hgt.le, max_eq_left hgt.le]
      have hs0_act : (if r.1 < s0.1 then gadgetIntActive #(inc v) (χ v) r.1 s0.1
          else gadgetIntActive #(inc v) (χ v) s0.1 r.1) = true := by
        by_cases hlt : r.1 < s0.1
        · simp only [hlt, ↓reduceIte]
          exact hbit_active r.1 s0.1 (by rwa [min_eq_left hlt.le, max_eq_right hlt.le] at hs0_bit)
        · have hgt : s0.1 < r.1 := by
            have : r.1 ≠ s0.1 := fun h => hs0_ne (Fin.ext h); omega
          simp only [hlt, ↓reduceIte]
          exact hbit_active s0.1 r.1 (by rwa [min_eq_right hgt.le, max_eq_left hgt.le] at hs0_bit)
      let e₀ := mkIntEdge v r ⟨s0.1, hs0_spec.1⟩ hs0_ne
      refine ⟨e₀, mem_union_right _ ((hint_inc_iff v r e₀).2 ⟨⟨s0.1, hs0_spec.1⟩, hs0_ne, hs0_act,
        rfl⟩).1,
        Edge.incident_mkPair_left _, ?_, ?_⟩
      · rw [hedgePoly_int enc v r ⟨s0.1, hs0_spec.1⟩ hs0_ne hs0_act,
          eval_gadgetIntPoly _ _ _ _ _ pt xLoc hval_pt, hs0_bit]
        simp
      · intro e heA hinc hne
        rcases mem_union.1 heA with hExt | hInt
        · obtain ⟨e', _, rfl⟩ := mem_image.1 hExt
          obtain ⟨hr, rfl⟩ := (hext_inc_iff v r e').1 hinc
          rw [hedgePoly_ext, hpt]
          have hxf : x (portEquiv v ⟨r.1, hr⟩).1 = false := by
            have := hext1 hr
            simp only [xLoc, hr, ↓reduceDIte] at this
            exact Bool.eq_false_iff.2 this
          simp [hxf]
        · obtain ⟨s, hne_rs, hact, rfl⟩ := (hint_inc_iff v r e).1 ⟨hInt, hinc⟩
          rw [hedgePoly_int enc v r s hne_rs hact, eval_gadgetIntPoly _ _ _ _ _ pt xLoc hval_pt]
          have hbit_f : gadgetIntBit #(inc v) (χ v) (min r.1 s.1) (max r.1 s.1) xLoc = false := by
            rw [Bool.eq_false_iff]; intro hbt
            have hs4 : s.1 < 4 := lt_of_lt_of_le s.2 (gadgetSize_le_four _ _)
            have hmem : (⟨s.1, hs4⟩ : Fin 4) ∈ intList := by
              simp only [intList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
              refine ⟨s.2, ?_⟩
              by_cases hlt : r.1 < s.1
              · simp only [hlt, ↓reduceIte]; rwa [min_eq_left hlt.le, max_eq_right hlt.le] at hbt
              · have hgt : s.1 < r.1 := by have : r.1 ≠ s.1 := fun h => hne_rs (Fin.ext h); omega
                simp only [hlt, hgt, ↓reduceIte]
                rwa [min_eq_right hgt.le, max_eq_left hgt.le] at hbt
            rw [hs0_eq, List.mem_singleton] at hmem
            have hs_val : s.1 = s0.1 := congrArg (fun x : Fin 4 => x.1) hmem
            have hs_eq : s = ⟨s0.1, hs0_spec.1⟩ := Fin.ext hs_val
            apply hne
            dsimp only [e₀, mkIntEdge]; cases hs_eq; rfl
          simp [hbit_f]

end GadgetEmbedding

end PaperLib.ProofComplexity
