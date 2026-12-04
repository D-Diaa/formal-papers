/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.IharaZeta
public import PaperLib.Combinatorics.SimpleGraph.HarmonicCover.DilatedCohomology
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.Algebra.Group.AddChar

/-!
# Artin--Ihara $L$-Functions and Two- and Three-Term Determinant Formulas

Oriented edge-voltage extensions, Frobenius cycle elements, edge/metric/Ihara Artin $L$-functions
attached to `ρ : AddChar G ℂ` on `TauCeti.SerreGraph`, and the Stark--Terras two-term and
Bass--Hashimoto three-term determinant formulas. Companion outline.

## Main definitions

* `PaperLib.HarmonicCover.IsOrientation.orientedVoltage`,
  `PaperLib.HarmonicCover.IsOrientation.orientedGain`,
  `PaperLib.HarmonicCover.RootedClosedWalk.frobeniusVoltage`,
  `PaperLib.HarmonicCover.PrimeCycle.frobeniusVoltage`.
* `PaperLib.HarmonicCover.edgeArtinL`, `PaperLib.HarmonicCover.metricArtinL`,
  `PaperLib.HarmonicCover.iharaArtinL`.
* `PaperLib.HarmonicCover.twistedHashimotoMatrix`, `PaperLib.HarmonicCover.edgeArtinLInv`,
  `PaperLib.HarmonicCover.metricArtinLInv`, `PaperLib.HarmonicCover.iharaArtinLInvPoly`,
  `PaperLib.HarmonicCover.iharaArtinLInv`.
* `PaperLib.HarmonicCover.twistedAdjMatrix`, `PaperLib.HarmonicCover.twistedBassMatrixDetPoly`.

## Main results

* `PaperLib.HarmonicCover.edgeArtinL_one`, `PaperLib.HarmonicCover.metricArtinL_one`,
  `PaperLib.HarmonicCover.iharaArtinL_one`.
* `PaperLib.HarmonicCover.edgeArtinL_starkTerras`,
  `PaperLib.HarmonicCover.metricArtinL_starkTerras`,
  `PaperLib.HarmonicCover.iharaArtinL_starkTerras`.
* `PaperLib.HarmonicCover.twistedAdjMatrix_apply_eq_sum_darts`,
  `PaperLib.HarmonicCover.iharaArtinLInvPoly_bass`,
  `PaperLib.HarmonicCover.iharaArtinLInv_bass`.

## References

* K. Hashimoto, *Zeta functions of finite graphs and representations of $p$-adic groups*,
  Automorphic Forms and Geometry of Arithmetic Varieties, Adv. Stud. Pure Math. 15,
  Academic Press, 1989, 211--280.
* H. Bass, *The Ihara-Selberg zeta function of a tree lattice*,
  Internat. J. Math. 3 (1992), 717--797.
* H. M. Stark and A. A. Terras, *Zeta functions of finite graphs and coverings*,
  Adv. Math. 121 (1996), 124--165.
* A. Terras, *Zeta Functions of Graphs*, Cambridge Univ. Press, 2010, Ch. 18--19,
  Theorems 18.15 and 19.3.
-/

public section

open scoped Matrix

universe u v w

namespace PaperLib.HarmonicCover

open TauCeti TauCeti.SerreGraph
open PaperLib.SerreGraph (adjMatrixInt valencyMatrixInt adjMatrixInt_apply
  valencyMatrixInt_apply_self valencyMatrixInt_apply_of_ne)

/-! ### Oriented Voltages, Multiplicative Gains, and Frobenius Elements -/

section OrientedVoltage

variable {Γ : SerreGraph.{u, v}} {O : Set Γ.E} (hO : Γ.IsOrientation O)
  {G : Type w} [AddCommGroup G] (η : O → G)

/-- Extension of an oriented edge-voltage `η : O → G` to all darts `Γ.E` via `η(rev d) = -η(d)`. -/
noncomputable def IsOrientation.orientedVoltage (d : Γ.E) : G := by
  classical exact if hd : d ∈ O then η ⟨d, hd⟩ else -η ⟨Γ.rev d, (hO.mem_rev_iff Γ d).mpr hd⟩

/-- Definitional unfolding of `PaperLib.HarmonicCover.IsOrientation.orientedVoltage`. -/
theorem IsOrientation.orientedVoltage_def (d : Γ.E) :
    IsOrientation.orientedVoltage hO η d = by
      classical
      exact if hd : d ∈ O then η ⟨d, hd⟩ else -η ⟨Γ.rev d, (hO.mem_rev_iff Γ d).mpr hd⟩ := by
  rfl

/-- Evaluation of `IsOrientation.orientedVoltage` on an oriented dart `d ∈ O`. -/
@[simp, grind =]
theorem IsOrientation.orientedVoltage_of_mem {d : Γ.E} (hd : d ∈ O) :
    IsOrientation.orientedVoltage hO η d = η ⟨d, hd⟩ := by
  dsimp [IsOrientation.orientedVoltage]; split_ifs; rfl

/-- Evaluation of `IsOrientation.orientedVoltage` on a dart `d ∉ O`. -/
@[simp, grind =]
theorem IsOrientation.orientedVoltage_of_notMem {d : Γ.E} (hd : d ∉ O) :
    IsOrientation.orientedVoltage hO η d = -η ⟨Γ.rev d, (hO.mem_rev_iff Γ d).mpr hd⟩ := by
  dsimp [IsOrientation.orientedVoltage]; split_ifs; rfl

/-- Evaluation of `IsOrientation.orientedVoltage` on a subtype element `e : O`. -/
@[grind =]
theorem IsOrientation.orientedVoltage_coe (e : O) :
    IsOrientation.orientedVoltage hO η e.1 = η e :=
  IsOrientation.orientedVoltage_of_mem hO η e.2

/-- Reversing a dart negates its oriented voltage: `η(rev d) = -η(d)`. -/
@[simp, grind =]
theorem IsOrientation.orientedVoltage_rev (d : Γ.E) :
    IsOrientation.orientedVoltage hO η (Γ.rev d) = -IsOrientation.orientedVoltage hO η d := by
  by_cases hd : d ∈ O
  · rw [IsOrientation.orientedVoltage_of_mem hO η hd,
      IsOrientation.orientedVoltage_of_notMem hO η (hO.rev_notMem_of_mem Γ d hd)]
    congr 2; exact Subtype.ext (Γ.rev_rev d)
  · rw [IsOrientation.orientedVoltage_of_notMem hO η hd,
      IsOrientation.orientedVoltage_of_mem hO η ((hO.mem_rev_iff Γ d).mpr hd), neg_neg]

/-- Multiplicative `Multiplicative G`-gain assignment induced by an oriented voltage `η : O → G`. -/
noncomputable def IsOrientation.orientedGain (d : Γ.E) : Multiplicative G :=
  Multiplicative.ofAdd (IsOrientation.orientedVoltage hO η d)

/-- Evaluation of `IsOrientation.orientedGain` at a dart `d : Γ.E`. -/
@[simp, grind =]
theorem IsOrientation.orientedGain_apply (d : Γ.E) :
    IsOrientation.orientedGain hO η d =
      Multiplicative.ofAdd (IsOrientation.orientedVoltage hO η d) := by rfl

/-- The multiplicative voltage `IsOrientation.orientedGain` is a valid gain assignment on `Γ`. -/
theorem IsOrientation.isGainAssignment_orientedGain :
    Γ.IsGainAssignment (IsOrientation.orientedGain hO η) := by
  intro d; simp [IsOrientation.orientedGain_apply, IsOrientation.orientedVoltage_rev, ofAdd_neg]

/-- The Frobenius voltage element `η(C) = ∑_{i} η(e_i) ∈ G` of a rooted closed walk `C`. -/
noncomputable def RootedClosedWalk.frobeniusVoltage (C : Γ.RootedClosedWalk) : G :=
  ∑ i : Fin C.len, IsOrientation.orientedVoltage hO η (C.darts i)

/-- Definitional unfolding of `PaperLib.HarmonicCover.RootedClosedWalk.frobeniusVoltage`. -/
theorem RootedClosedWalk.frobeniusVoltage_def (C : Γ.RootedClosedWalk) :
    RootedClosedWalk.frobeniusVoltage hO η C =
      ∑ i : Fin C.len, IsOrientation.orientedVoltage hO η (C.darts i) := by rfl

private def cyclicShiftEquiv {n : ℕ} (hn : 0 < n) (r : ℕ) : Fin n ≃ Fin n where
  toFun i := ⟨(i.1 + r) % n, Nat.mod_lt _ hn⟩
  invFun j := ⟨(j.1 + (n - r % n)) % n, Nat.mod_lt _ hn⟩
  left_inv i := Fin.ext <| by
    have h1 := Nat.div_add_mod r n; have h2 := Nat.mod_lt r hn
    dsimp; rw [Nat.mod_add_mod, show i.1 + r + (n - r % n) = i.1 + n * (r / n) + n by omega,
      Nat.add_right_comm, Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  right_inv j := Fin.ext <| by
    have h1 := Nat.div_add_mod r n; have h2 := Nat.mod_lt r hn
    dsimp; rw [Nat.mod_add_mod, show j.1 + (n - r % n) + r = j.1 + n * (r / n) + n by omega,
      Nat.add_right_comm, Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

/-- Cyclic rotation preserves `RootedClosedWalk.frobeniusVoltage`. -/
@[simp, grind =]
theorem RootedClosedWalk.frobeniusVoltage_rotate (C : Γ.RootedClosedWalk) (r : ℕ) :
    RootedClosedWalk.frobeniusVoltage hO η (C.rotate r) =
      RootedClosedWalk.frobeniusVoltage hO η C := by
  rw [RootedClosedWalk.frobeniusVoltage_def, RootedClosedWalk.frobeniusVoltage_def]
  exact Fintype.sum_equiv ((finCongr (C.len_rotate r)).trans (cyclicShiftEquiv C.len_pos r))
    (fun i ↦ IsOrientation.orientedVoltage hO η ((C.rotate r).darts i))
    (fun j ↦ IsOrientation.orientedVoltage hO η (C.darts j))
    fun i ↦ by rw [C.darts_rotate r]; rfl

/-- The Frobenius voltage of a `c`-fold repeated walk equals `c • frobeniusVoltage hO η C`. -/
@[simp, grind =]
theorem RootedClosedWalk.frobeniusVoltage_repeatWalk (C : Γ.RootedClosedWalk)
    {c : ℕ} (hc : 0 < c) :
    RootedClosedWalk.frobeniusVoltage hO η (C.repeatWalk c hc) =
      c • RootedClosedWalk.frobeniusVoltage hO η C := by
  induction c with
  | zero => omega
  | succ c ih =>
    rcases Nat.eq_zero_or_pos c with rfl | hc'
    · rw [C.repeatWalk_one, one_nsmul]
    · let eqv : Fin (c * C.len) ⊕ Fin C.len ≃ Fin (C.repeatWalk (c + 1) hc).len :=
        (finSumFinEquiv.trans (finCongr (Nat.succ_mul c C.len).symm)).trans
          (finCongr (C.len_repeatWalk (c + 1) hc).symm)
      rw [RootedClosedWalk.frobeniusVoltage_def, ← eqv.sum_comp _, Fintype.sum_sum_type,
        succ_nsmul, ← ih hc', RootedClosedWalk.frobeniusVoltage_def,
        RootedClosedWalk.frobeniusVoltage_def, ← (finCongr (C.len_repeatWalk c hc').symm).sum_comp]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun x _ ↦ by rw [C.darts_repeatWalk, C.darts_repeatWalk]; rfl)
        (Finset.sum_congr rfl fun y _ ↦ ?_)
      rw [C.darts_repeatWalk]
      exact congrArg (fun j : Fin C.len ↦ IsOrientation.orientedVoltage hO η (C.darts j))
        (Fin.ext (by dsimp [eqv]; rw [Nat.mul_comm c C.len, Nat.mul_add_mod,
          Nat.mod_eq_of_lt y.2]))

private lemma orientedVoltage_sub_of_coboundary {η₁ η₂ : O → G} {φ : Γ.V → G}
    (hcob : ∀ e : O, η₂ e - η₁ e = φ (Γ.tgt e.1) - φ (Γ.src e.1)) (d : Γ.E) :
    IsOrientation.orientedVoltage hO η₂ d - IsOrientation.orientedVoltage hO η₁ d =
      φ (Γ.tgt d) - φ (Γ.src d) := by
  by_cases hd : d ∈ O
  · rw [IsOrientation.orientedVoltage_of_mem hO η₂ hd,
      IsOrientation.orientedVoltage_of_mem hO η₁ hd]
    exact hcob ⟨d, hd⟩
  · have hrev : Γ.rev d ∈ O := (hO.mem_rev_iff Γ d).mpr hd
    rw [IsOrientation.orientedVoltage_of_notMem hO η₂ hd,
      IsOrientation.orientedVoltage_of_notMem hO η₁ hd,
      neg_sub_neg, ← neg_sub, hcob ⟨Γ.rev d, hrev⟩, Γ.tgt_rev, Γ.src_rev]; abel

/-- Cohomologous voltage assignments yield identical Frobenius elements on every closed walk. -/
theorem RootedClosedWalk.frobeniusVoltage_eq_of_coboundary {η₁ η₂ : O → G} {φ : Γ.V → G}
    (hcob : ∀ e : O, η₂ e - η₁ e = φ (Γ.tgt e.1) - φ (Γ.src e.1)) (C : Γ.RootedClosedWalk) :
    RootedClosedWalk.frobeniusVoltage hO η₂ C = RootedClosedWalk.frobeniusVoltage hO η₁ C := by
  apply sub_eq_zero.mp; dsimp only [RootedClosedWalk.frobeniusVoltage]
  rw [← Finset.sum_sub_distrib]
  simp_rw [orientedVoltage_sub_of_coboundary hO hcob, Finset.sum_sub_distrib]
  have hcont : ∑ i : Fin C.len, φ (Γ.tgt (C.darts i)) =
      ∑ i : Fin C.len, φ (Γ.src (C.darts (C.nextIdx i))) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [C.contiguous i]
      exact congrArg (fun j ↦ φ (Γ.src (C.darts j))) (Fin.ext (C.val_nextIdx i).symm)
  have hshift : ∑ i : Fin C.len, φ (Γ.src (C.darts (C.nextIdx i))) =
      ∑ i : Fin C.len, φ (Γ.src (C.darts i)) :=
    Fintype.sum_equiv (cyclicShiftEquiv C.len_pos 1) _ _ fun i ↦
      congrArg (fun j ↦ φ (Γ.src (C.darts j))) (Fin.ext (C.val_nextIdx i))
  rw [hcont, hshift, sub_self]

private noncomputable def primeCycleRep (P : Γ.PrimeCycle) : Γ.PrimitiveClosedWalk :=
  Classical.choose (TauCeti.SerreGraph.PrimeCycle.mk_surjective P)

/-- The Frobenius voltage element `η(P) ∈ G` of a prime cycle `P : Γ.PrimeCycle`. -/
noncomputable def PrimeCycle.frobeniusVoltage (P : Γ.PrimeCycle) : G :=
  RootedClosedWalk.frobeniusVoltage hO η (primeCycleRep P).1

/-- Evaluation of `PrimeCycle.frobeniusVoltage` on `TauCeti.SerreGraph.PrimeCycle.mk C`. -/
@[simp, grind =]
theorem PrimeCycle.frobeniusVoltage_mk (C : Γ.PrimitiveClosedWalk) :
    PrimeCycle.frobeniusVoltage hO η (TauCeti.SerreGraph.PrimeCycle.mk C) =
      RootedClosedWalk.frobeniusVoltage hO η C.1 := by
  obtain ⟨r, hr⟩ := (TauCeti.SerreGraph.PrimeCycle.mk_eq_mk_iff
    (primeCycleRep (TauCeti.SerreGraph.PrimeCycle.mk C)) C).mp
    (Classical.choose_spec
      (TauCeti.SerreGraph.PrimeCycle.mk_surjective (TauCeti.SerreGraph.PrimeCycle.mk C)))
  simp [PrimeCycle.frobeniusVoltage, ← hr]

/-- Cohomologous voltage assignments yield identical Frobenius elements on every prime cycle. -/
theorem PrimeCycle.frobeniusVoltage_eq_of_coboundary {η₁ η₂ : O → G} {φ : Γ.V → G}
    (hcob : ∀ e : O, η₂ e - η₁ e = φ (Γ.tgt e.1) - φ (Γ.src e.1)) (P : Γ.PrimeCycle) :
    PrimeCycle.frobeniusVoltage hO η₂ P = PrimeCycle.frobeniusVoltage hO η₁ P := by
  induction P using TauCeti.SerreGraph.PrimeCycle.ind with
  | _ C => simpa using RootedClosedWalk.frobeniusVoltage_eq_of_coboundary hO hcob C.1

/-- Twisting the edge norm of a closed walk by `ρ(η(C))` equals the edge norm of the twisted
transition weights `(e, f) ↦ ρ(η(e)) w(e, f)`. -/
theorem RootedClosedWalk.map_frobeniusVoltage_mul_edgeNorm (C : Γ.RootedClosedWalk)
    (ρ : AddChar G ℂ) (w : Γ.E → Γ.E → ℂ) :
    ρ (RootedClosedWalk.frobeniusVoltage hO η C) * C.edgeNorm w =
      C.edgeNorm (fun e f ↦ ρ (IsOrientation.orientedVoltage hO η e) * w e f) := by
  rw [RootedClosedWalk.frobeniusVoltage_def, AddChar.map_sum_eq_prod,
    TauCeti.SerreGraph.RootedClosedWalk.edgeNorm_def,
    TauCeti.SerreGraph.RootedClosedWalk.edgeNorm_def, ← Finset.prod_mul_distrib]

/-- Twisting the edge norm of a prime cycle by `ρ(η(P))` equals the edge norm of the twisted
transition weights `(e, f) ↦ ρ(η(e)) w(e, f)`. -/
theorem PrimeCycle.map_frobeniusVoltage_mul_edgeNorm (P : Γ.PrimeCycle)
    (ρ : AddChar G ℂ) (w : Γ.E → Γ.E → ℂ) :
    ρ (PrimeCycle.frobeniusVoltage hO η P) * P.edgeNorm w =
      P.edgeNorm (fun e f ↦ ρ (IsOrientation.orientedVoltage hO η e) * w e f) := by
  induction P using TauCeti.SerreGraph.PrimeCycle.ind with
  | _ C => simpa using RootedClosedWalk.map_frobeniusVoltage_mul_edgeNorm hO η C.1 ρ w

end OrientedVoltage

/-! ### Artin--Ihara $L$-Functions (Euler Products and Specializations) -/

section ArtinLDefinitions

variable (Γ : SerreGraph.{u, v}) {O : Set Γ.E} (hO : Γ.IsOrientation O)
  {G : Type w} [AddCommGroup G] (η : O → G) (ρ : AddChar G ℂ)

/-- The edge Artin $L$-function `L_E(w, η, ρ; Γ) = ∏_{P ∈ 𝔓(Γ)} (1 - ρ(η(P)) N_E(P, w))⁻¹`. -/
noncomputable def edgeArtinL (w : Γ.E → Γ.E → ℂ) : ℂ :=
  ∏' P : Γ.PrimeCycle, (1 - ρ (PrimeCycle.frobeniusVoltage hO η P) * P.edgeNorm w)⁻¹

/-- Definitional unfolding of `PaperLib.HarmonicCover.edgeArtinL`. -/
theorem edgeArtinL_def (w : Γ.E → Γ.E → ℂ) :
    edgeArtinL Γ hO η ρ w =
      ∏' P : Γ.PrimeCycle, (1 - ρ (PrimeCycle.frobeniusVoltage hO η P) * P.edgeNorm w)⁻¹ := by rfl

/-- The metric Artin $L$-function `L_M(s, x, η, ρ; Γ) = ∏_{P ∈ 𝔓(Γ)} (1 - ρ(η(P)) s^{ℓ_x(P)})⁻¹`. -/
noncomputable def metricArtinL (s : ℂ) (x : Γ.Edge → ℂ) : ℂ :=
  ∏' P : Γ.PrimeCycle, (1 - ρ (PrimeCycle.frobeniusVoltage hO η P) * s ^ P.metricLength x)⁻¹

/-- Definitional unfolding of `PaperLib.HarmonicCover.metricArtinL`. -/
theorem metricArtinL_def (s : ℂ) (x : Γ.Edge → ℂ) :
    metricArtinL Γ hO η ρ s x =
      ∏' P : Γ.PrimeCycle,
        (1 - ρ (PrimeCycle.frobeniusVoltage hO η P) * s ^ P.metricLength x)⁻¹ := by rfl

/-- The Artin--Ihara $L$-function `L(s, η, ρ; Γ) = ∏_{P ∈ 𝔓(Γ)} (1 - ρ(η(P)) s^{|P|})⁻¹`. -/
noncomputable def iharaArtinL (s : ℂ) : ℂ :=
  ∏' P : Γ.PrimeCycle, (1 - ρ (PrimeCycle.frobeniusVoltage hO η P) * s ^ P.length)⁻¹

/-- Definitional unfolding of `PaperLib.HarmonicCover.iharaArtinL`. -/
theorem iharaArtinL_def (s : ℂ) :
    iharaArtinL Γ hO η ρ s =
      ∏' P : Γ.PrimeCycle, (1 - ρ (PrimeCycle.frobeniusVoltage hO η P) * s ^ P.length)⁻¹ := by rfl

/-- `edgeArtinL Γ` equals `Γ.edgeZeta` on the `ρ`-twisted weights `(e, f) ↦ ρ(η(e)) w(e, f)`. -/
theorem edgeArtinL_eq_edgeZeta (w : Γ.E → Γ.E → ℂ) :
    edgeArtinL Γ hO η ρ w =
      Γ.edgeZeta (fun e f ↦ ρ (IsOrientation.orientedVoltage hO η e) * w e f) := by
  rw [edgeArtinL_def, edgeZeta_def]; congr 1; ext P
  rw [PrimeCycle.map_frobeniusVoltage_mul_edgeNorm]

/-- For `s ≠ 0`, `metricArtinL Γ hO η ρ s x` specializes `edgeArtinL` at `s ^ x (Γ.edge e)`. -/
theorem metricArtinL_eq_edgeArtinL {s : ℂ} (hs : s ≠ 0) (x : Γ.Edge → ℂ) :
    metricArtinL Γ hO η ρ s x = edgeArtinL Γ hO η ρ (fun e _ ↦ s ^ x (Γ.edge e)) := by
  rw [metricArtinL_def, edgeArtinL_def]; congr 1; ext P; rw [Γ.cpow_metricLength_eq_edgeNorm hs x P]

/-- Setting `x = 1` specializes `metricArtinL Γ` to `iharaArtinL Γ`. -/
theorem iharaArtinL_eq_metricArtinL_one (s : ℂ) :
    iharaArtinL Γ hO η ρ s = metricArtinL Γ hO η ρ s (fun _ ↦ 1) := by
  rw [iharaArtinL_def, metricArtinL_def]; congr 1; ext P
  induction P using TauCeti.SerreGraph.PrimeCycle.ind with
  | _ C =>
    simp [TauCeti.SerreGraph.PrimeCycle.length_mk, TauCeti.SerreGraph.PrimeCycle.metricLength_mk]

/-- At the trivial character `ρ = 1`, `edgeArtinL Γ` reduces to `Γ.edgeZeta`. -/
@[simp, grind =]
theorem edgeArtinL_one (w : Γ.E → Γ.E → ℂ) :
    edgeArtinL Γ hO η 1 w = Γ.edgeZeta w := by rw [edgeArtinL_def, edgeZeta_def]; simp

/-- At the trivial character `ρ = 1`, `metricArtinL Γ` reduces to `Γ.metricZeta`. -/
@[simp, grind =]
theorem metricArtinL_one (s : ℂ) (x : Γ.Edge → ℂ) :
    metricArtinL Γ hO η 1 s x = Γ.metricZeta s x := by rw [metricArtinL_def, metricZeta_def]; simp

/-- At the trivial character `ρ = 1`, `iharaArtinL Γ` reduces to `Γ.iharaZeta`. -/
@[simp, grind =]
theorem iharaArtinL_one (s : ℂ) :
    iharaArtinL Γ hO η 1 s = Γ.iharaZeta s := by rw [iharaArtinL_def, iharaZeta_def]; simp

private lemma tprod_coboundary {f : Γ.PrimeCycle → G → ℂ} {η₁ η₂ : O → G} {φ : Γ.V → G}
    (hcob : ∀ e : O, η₂ e - η₁ e = φ (Γ.tgt e.1) - φ (Γ.src e.1)) :
    (∏' P : Γ.PrimeCycle, f P (PrimeCycle.frobeniusVoltage hO η₂ P)) =
      ∏' P : Γ.PrimeCycle, f P (PrimeCycle.frobeniusVoltage hO η₁ P) := by
  congr 1; ext P; rw [PrimeCycle.frobeniusVoltage_eq_of_coboundary hO hcob P]

/-- Cohomologous voltage assignments define the same edge Artin $L$-function. -/
theorem edgeArtinL_eq_of_coboundary {η₁ η₂ : O → G} {φ : Γ.V → G}
    (hcob : ∀ e : O, η₂ e - η₁ e = φ (Γ.tgt e.1) - φ (Γ.src e.1)) (w : Γ.E → Γ.E → ℂ) :
    edgeArtinL Γ hO η₂ ρ w = edgeArtinL Γ hO η₁ ρ w :=
  tprod_coboundary Γ hO (f := fun P g ↦ (1 - ρ g * P.edgeNorm w)⁻¹) hcob

/-- Cohomologous voltage assignments define the same metric Artin $L$-function. -/
theorem metricArtinL_eq_of_coboundary {η₁ η₂ : O → G} {φ : Γ.V → G}
    (hcob : ∀ e : O, η₂ e - η₁ e = φ (Γ.tgt e.1) - φ (Γ.src e.1)) (s : ℂ) (x : Γ.Edge → ℂ) :
    metricArtinL Γ hO η₂ ρ s x = metricArtinL Γ hO η₁ ρ s x :=
  tprod_coboundary Γ hO (f := fun P g ↦ (1 - ρ g * s ^ P.metricLength x)⁻¹) hcob

/-- Cohomologous voltage assignments define the same Artin--Ihara $L$-function. -/
theorem iharaArtinL_eq_of_coboundary {η₁ η₂ : O → G} {φ : Γ.V → G}
    (hcob : ∀ e : O, η₂ e - η₁ e = φ (Γ.tgt e.1) - φ (Γ.src e.1)) (s : ℂ) :
    iharaArtinL Γ hO η₂ ρ s = iharaArtinL Γ hO η₁ ρ s :=
  tprod_coboundary Γ hO (f := fun P g ↦ (1 - ρ g * s ^ P.length)⁻¹) hcob

end ArtinLDefinitions

/-! ### Twisted Hashimoto Matrix and Stark--Terras Two-Term Formula -/

section TwistedHashimoto

variable (Γ : SerreGraph.{u, v}) {O : Set Γ.E} (hO : Γ.IsOrientation O)
  {G : Type w} [AddCommGroup G] (η : O → G) (ρ : AddChar G ℂ)

/-- The `ρ`-twisted Hashimoto matrix `W_ρ` with entry `ρ(η(e)) w(e, f)` on non-backtracking
dart pairs `(e, f)` and `0` otherwise. -/
noncomputable def twistedHashimotoMatrix (w : Γ.E → Γ.E → ℂ) : Matrix Γ.E Γ.E ℂ :=
  Γ.hashimotoMatrix (fun e f ↦ ρ (IsOrientation.orientedVoltage hO η e) * w e f)

/-- Entry formula for `PaperLib.HarmonicCover.twistedHashimotoMatrix`. -/
@[simp, grind =]
theorem twistedHashimotoMatrix_apply [DecidableEq Γ.V] [DecidableEq Γ.E]
    (w : Γ.E → Γ.E → ℂ) (e f : Γ.E) :
    twistedHashimotoMatrix Γ hO η ρ w e f =
      if Γ.tgt e = Γ.src f ∧ f ≠ Γ.rev e then
        ρ (IsOrientation.orientedVoltage hO η e) * w e f
      else 0 := by
  dsimp only [twistedHashimotoMatrix]; rw [hashimotoMatrix_apply]

/-- At `ρ = 1`, `twistedHashimotoMatrix Γ` reduces to `Γ.hashimotoMatrix`. -/
@[simp, grind =]
theorem twistedHashimotoMatrix_one (w : Γ.E → Γ.E → ℂ) :
    twistedHashimotoMatrix Γ hO η 1 w = Γ.hashimotoMatrix w := by
  dsimp only [twistedHashimotoMatrix]; simp

/-- The determinant reciprocal `det (I - W_ρ)` of the edge Artin $L$-function. -/
noncomputable def edgeArtinLInv [Finite Γ.E] (w : Γ.E → Γ.E → ℂ) : ℂ :=
  Γ.edgeZetaInv (fun e f ↦ ρ (IsOrientation.orientedVoltage hO η e) * w e f)

/-- Definitional unfolding of `PaperLib.HarmonicCover.edgeArtinLInv`. -/
theorem edgeArtinLInv_def [Finite Γ.E] (w : Γ.E → Γ.E → ℂ) :
    edgeArtinLInv Γ hO η ρ w =
      Γ.edgeZetaInv (fun e f ↦ ρ (IsOrientation.orientedVoltage hO η e) * w e f) := by rfl

/-- Explicit determinant formula `edgeArtinLInv Γ hO η ρ w = det (I - W_ρ)`. -/
theorem edgeArtinLInv_eq_det [Fintype Γ.E] [DecidableEq Γ.E] (w : Γ.E → Γ.E → ℂ) :
    edgeArtinLInv Γ hO η ρ w = (1 - twistedHashimotoMatrix Γ hO η ρ w).det := by
  rw [edgeArtinLInv_def, Γ.edgeZetaInv_eq]; rfl

/-- At `ρ = 1`, `edgeArtinLInv Γ` reduces to `Γ.edgeZetaInv`. -/
@[simp, grind =]
theorem edgeArtinLInv_one [Finite Γ.E] (w : Γ.E → Γ.E → ℂ) :
    edgeArtinLInv Γ hO η 1 w = Γ.edgeZetaInv w := by rw [edgeArtinLInv_def]; simp

/-- The determinant reciprocal `det (I - W_{ρ, x}(s))` of the metric Artin $L$-function. -/
noncomputable def metricArtinLInv [Finite Γ.E] (s : ℂ) (x : Γ.Edge → ℂ) : ℂ :=
  edgeArtinLInv Γ hO η ρ (fun e _ ↦ s ^ x (Γ.edge e))

/-- Definitional unfolding of `PaperLib.HarmonicCover.metricArtinLInv`. -/
theorem metricArtinLInv_def [Finite Γ.E] (s : ℂ) (x : Γ.Edge → ℂ) :
    metricArtinLInv Γ hO η ρ s x =
      edgeArtinLInv Γ hO η ρ (fun e _ ↦ s ^ x (Γ.edge e)) := by rfl

/-- At `ρ = 1`, `metricArtinLInv Γ` reduces to `Γ.metricZetaInv`. -/
@[simp, grind =]
theorem metricArtinLInv_one [Finite Γ.E] (s : ℂ) (x : Γ.Edge → ℂ) :
    metricArtinLInv Γ hO η 1 s x = Γ.metricZetaInv s x := by
  rw [metricArtinLInv_def, edgeArtinLInv_one, metricZetaInv_def]

/-- The Artin--Ihara $L$-function reciprocal polynomial `det (I - X W_ρ) ∈ ℂ[X]`. -/
noncomputable def iharaArtinLInvPoly [Finite Γ.E] : Polynomial ℂ :=
  Γ.edgeZetaInv (fun e _ ↦ Polynomial.C (ρ (IsOrientation.orientedVoltage hO η e)) * Polynomial.X)

/-- Definitional unfolding of `PaperLib.HarmonicCover.iharaArtinLInvPoly`. -/
theorem iharaArtinLInvPoly_def [Finite Γ.E] :
    iharaArtinLInvPoly Γ hO η ρ =
      Γ.edgeZetaInv
        (fun e _ ↦ Polynomial.C (ρ (IsOrientation.orientedVoltage hO η e)) * Polynomial.X) := by
  rfl

private lemma det_one_sub_map_hashimoto {R S : Type*} [Fintype Γ.E] [DecidableEq Γ.E]
    [CommRing R] [CommRing S] (φ : R →+* S) (w : Γ.E → Γ.E → R) :
    φ (1 - Γ.hashimotoMatrix w).det = (1 - Γ.hashimotoMatrix (fun e f ↦ φ (w e f))).det := by
  classical
  rw [RingHom.map_det]; congr 1; apply Matrix.ext; intro e f
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
    map_sub, hashimotoMatrix_apply]; split_ifs <;> simp

/-- At `ρ = 1`, `iharaArtinLInvPoly Γ` equals `Γ.iharaZetaInvPoly.map (Int.castRingHom ℂ)`. -/
@[simp, grind =]
theorem iharaArtinLInvPoly_one [Finite Γ.E] :
    iharaArtinLInvPoly Γ hO η 1 = Γ.iharaZetaInvPoly.map (Int.castRingHom ℂ) := by
  classical
  let _ : Fintype Γ.E := Fintype.ofFinite Γ.E
  rw [iharaArtinLInvPoly_def, Γ.edgeZetaInv_eq, Γ.iharaZetaInvPoly_def, Γ.edgeZetaInv_eq,
    ← Polynomial.coe_mapRingHom, det_one_sub_map_hashimoto]; simp

/-- The complex Artin--Ihara $L$-function reciprocal `det (I - s W_ρ)`. -/
noncomputable def iharaArtinLInv [Finite Γ.E] (s : ℂ) : ℂ :=
  edgeArtinLInv Γ hO η ρ (fun _ _ ↦ s)

/-- Definitional unfolding of `PaperLib.HarmonicCover.iharaArtinLInv`. -/
theorem iharaArtinLInv_def [Finite Γ.E] (s : ℂ) :
    iharaArtinLInv Γ hO η ρ s = edgeArtinLInv Γ hO η ρ (fun _ _ ↦ s) := by rfl

/-- Setting `x = 1` specializes `metricArtinLInv Γ` to `iharaArtinLInv Γ`. -/
theorem iharaArtinLInv_eq_metricArtinLInv_one [Finite Γ.E] (s : ℂ) :
    iharaArtinLInv Γ hO η ρ s = metricArtinLInv Γ hO η ρ s (fun _ ↦ 1) := by
  rw [iharaArtinLInv_def, metricArtinLInv_def]; simp

/-- At `ρ = 1`, `iharaArtinLInv Γ` reduces to `Γ.iharaZetaInv`. -/
@[simp, grind =]
theorem iharaArtinLInv_one [Finite Γ.E] (s : ℂ) :
    iharaArtinLInv Γ hO η 1 s = Γ.iharaZetaInv s := by
  rw [iharaArtinLInv_def, edgeArtinLInv_one, iharaZetaInv_def]

/-- Evaluating `iharaArtinLInvPoly Γ` at `s : ℂ` gives `iharaArtinLInv Γ hO η ρ s`. -/
theorem iharaArtinLInv_eq_aeval [Finite Γ.E] (s : ℂ) :
    iharaArtinLInv Γ hO η ρ s = Polynomial.aeval s (iharaArtinLInvPoly Γ hO η ρ) := by
  classical
  let _ : Fintype Γ.E := Fintype.ofFinite Γ.E
  rw [iharaArtinLInv_def, edgeArtinLInv_eq_det Γ hO η ρ, iharaArtinLInvPoly_def, Γ.edgeZetaInv_eq,
    ← AlgHom.coe_toRingHom, det_one_sub_map_hashimoto]
  congr 1; ext e f; simp [twistedHashimotoMatrix]

/-- **Stark--Terras Two-Term Formula (Edge)**: for `∀ e f, ‖w e f‖ * (Nat.card Γ.E : ℝ) < 1`,
`edgeArtinL Γ hO η ρ w` is multipliable, nonzero, with inverse `edgeArtinLInv Γ hO η ρ w`. -/
theorem edgeArtinL_starkTerras [Finite Γ.E] [Finite G] (w : Γ.E → Γ.E → ℂ)
    (hw : ∀ e f : Γ.E, ‖w e f‖ * (Nat.card Γ.E : ℝ) < 1) :
    Multipliable (fun P : Γ.PrimeCycle ↦
        (1 - ρ (PrimeCycle.frobeniusVoltage hO η P) * P.edgeNorm w)⁻¹) ∧
      edgeArtinL Γ hO η ρ w ≠ 0 ∧
      (edgeArtinL Γ hO η ρ w)⁻¹ = edgeArtinLInv Γ hO η ρ w := by
  have hst := Γ.edgeZeta_starkTerras (fun e f ↦ ρ (IsOrientation.orientedVoltage hO η e) * w e f)
    fun e f ↦ by rw [norm_mul, ρ.norm_apply, one_mul]; exact hw e f
  have hterm :
      (fun P : Γ.PrimeCycle ↦ (1 - ρ (PrimeCycle.frobeniusVoltage hO η P) * P.edgeNorm w)⁻¹) =
        fun P : Γ.PrimeCycle ↦
          (1 - P.edgeNorm (fun e f ↦ ρ (IsOrientation.orientedVoltage hO η e) * w e f))⁻¹ :=
    funext fun P ↦ by rw [PrimeCycle.map_frobeniusVoltage_mul_edgeNorm hO η P ρ w]
  rwa [hterm, edgeArtinL_eq_edgeZeta Γ hO η ρ w, edgeArtinLInv_def]

/-- **Stark--Terras Two-Term Formula (Metric)**: for `s ≠ 0` and
`∀ q, ‖s ^ x q‖ * (Nat.card Γ.E : ℝ) < 1`, `metricArtinL Γ` is the inverse of
`metricArtinLInv Γ`. -/
theorem metricArtinL_starkTerras [Finite Γ.E] [Finite G] {s : ℂ} (hs : s ≠ 0)
    (x : Γ.Edge → ℂ) (hx : ∀ q : Γ.Edge, ‖s ^ x q‖ * (Nat.card Γ.E : ℝ) < 1) :
    Multipliable (fun P : Γ.PrimeCycle ↦
        (1 - ρ (PrimeCycle.frobeniusVoltage hO η P) * s ^ P.metricLength x)⁻¹) ∧
      metricArtinL Γ hO η ρ s x ≠ 0 ∧
      (metricArtinL Γ hO η ρ s x)⁻¹ = metricArtinLInv Γ hO η ρ s x := by
  have hst :=
    edgeArtinL_starkTerras Γ hO η ρ (fun e _ ↦ s ^ x (Γ.edge e)) fun e _ ↦ hx (Γ.edge e)
  have hterm :
      (fun P : Γ.PrimeCycle ↦
          (1 - ρ (PrimeCycle.frobeniusVoltage hO η P) * s ^ P.metricLength x)⁻¹) =
        fun P : Γ.PrimeCycle ↦
          (1 - ρ (PrimeCycle.frobeniusVoltage hO η P) *
            P.edgeNorm (fun e _ ↦ s ^ x (Γ.edge e)))⁻¹ :=
    funext fun P ↦ by rw [Γ.cpow_metricLength_eq_edgeNorm hs x P]
  rwa [hterm, metricArtinL_eq_edgeArtinL Γ hO η ρ hs x, metricArtinLInv_def]

/-- **Stark--Terras Two-Term Formula (Artin--Ihara)**: for `‖s‖ * (Nat.card Γ.E : ℝ) < 1`,
`iharaArtinL Γ hO η ρ s` is multipliable, nonzero, with inverse `iharaArtinLInv Γ hO η ρ s`. -/
theorem iharaArtinL_starkTerras [Finite Γ.E] [Finite G] {s : ℂ}
    (hs : ‖s‖ * (Nat.card Γ.E : ℝ) < 1) :
    Multipliable (fun P : Γ.PrimeCycle ↦
        (1 - ρ (PrimeCycle.frobeniusVoltage hO η P) * s ^ P.length)⁻¹) ∧
      iharaArtinL Γ hO η ρ s ≠ 0 ∧
      (iharaArtinL Γ hO η ρ s)⁻¹ = iharaArtinLInv Γ hO η ρ s := by
  have hst := edgeArtinL_starkTerras Γ hO η ρ (fun _ _ ↦ s) fun _ _ ↦ hs
  have hterm :
      (fun P : Γ.PrimeCycle ↦ (1 - ρ (PrimeCycle.frobeniusVoltage hO η P) * s ^ P.length)⁻¹) =
        fun P : Γ.PrimeCycle ↦
          (1 - ρ (PrimeCycle.frobeniusVoltage hO η P) * P.edgeNorm (fun _ _ ↦ s))⁻¹ :=
    funext fun P ↦ by
      induction P using TauCeti.SerreGraph.PrimeCycle.ind with
      | _ C =>
        simp [TauCeti.SerreGraph.PrimeCycle.length_mk,
          TauCeti.SerreGraph.PrimeCycle.edgeNorm_mk,
          TauCeti.SerreGraph.RootedClosedWalk.edgeNorm_def]
  rwa [hterm, show iharaArtinL Γ hO η ρ s = edgeArtinL Γ hO η ρ (fun _ _ ↦ s) by
    rw [iharaArtinL_def, edgeArtinL_def, hterm], iharaArtinLInv_def]

end TwistedHashimoto

/-! ### Twisted Adjacency Matrix and Bass--Hashimoto Three-Term Formula -/

section TwistedBassHashimoto

open Polynomial (C X)

variable (Γ : SerreGraph.{u, v}) {O : Set Γ.E} (hO : Γ.IsOrientation O)
  {G : Type w} [AddCommGroup G] (η : O → G) (ρ : AddChar G ℂ)

/-- The `ρ`-twisted adjacency matrix `A_ρ` of `Γ`. -/
noncomputable def twistedAdjMatrix [Finite Γ.E] : Matrix Γ.V Γ.V ℂ := by
  classical
  let _ := hO; let _ : Fintype Γ.E := Fintype.ofFinite Γ.E
  exact fun u v ↦ (∑ e : O with Γ.src e.1 = u ∧ Γ.tgt e.1 = v, ρ (η e)) +
    (∑ e : O with Γ.src e.1 = v ∧ Γ.tgt e.1 = u, starRingEnd ℂ (ρ (η e)))

/-- Explicit entry formula for `PaperLib.HarmonicCover.twistedAdjMatrix`. -/
theorem twistedAdjMatrix_apply [Finite Γ.E] [Fintype O] [DecidableEq Γ.V] (u v : Γ.V) :
    twistedAdjMatrix Γ hO η ρ u v =
      (∑ e : O with Γ.src e.1 = u ∧ Γ.tgt e.1 = v, ρ (η e)) +
        (∑ e : O with Γ.src e.1 = v ∧ Γ.tgt e.1 = u, starRingEnd ℂ (ρ (η e))) := by
  classical
  dsimp only [twistedAdjMatrix]
  exact congrArg₂ (· + ·) (Finset.sum_congr (by ext e; simp) fun _ _ ↦ rfl)
    (Finset.sum_congr (by ext e; simp) fun _ _ ↦ rfl)

private noncomputable def orientationSumEquiv : O ⊕ O ≃ Γ.E where
  toFun := Sum.elim (fun e ↦ e.1) (fun e ↦ Γ.rev e.1)
  invFun d := by
    classical exact if hd : d ∈ O then .inl ⟨d, hd⟩ else .inr ⟨Γ.rev d, (hO.mem_rev_iff Γ d).mpr hd⟩
  left_inv x := by
    classical rcases x with e | e <;> dsimp <;> split_ifs with h
    · rfl
    · exact False.elim (h e.2)
    · exact False.elim (hO.rev_notMem_of_mem Γ e.1 e.2 h)
    · exact congrArg Sum.inr (Subtype.ext (Γ.rev_rev e.1))
  right_inv d := by classical dsimp; split_ifs <;> simp [Γ.rev_rev]

/-- Orientation-free dart-sum formula `(A_ρ)_{u v} = ∑_{d : src d = u, tgt d = v} ρ(η(d))`. -/
theorem twistedAdjMatrix_apply_eq_sum_darts [Fintype Γ.E] [DecidableEq Γ.V] [Finite G]
    (u v : Γ.V) :
    twistedAdjMatrix Γ hO η ρ u v =
      ∑ d : Γ.E with Γ.src d = u ∧ Γ.tgt d = v, ρ (IsOrientation.orientedVoltage hO η d) := by
  classical
  dsimp only [twistedAdjMatrix]
  rw [Subsingleton.elim (Fintype.ofFinite Γ.E) ‹Fintype Γ.E›, Finset.sum_filter,
    Finset.sum_filter, Finset.sum_filter, ← (orientationSumEquiv Γ hO).sum_comp
      (fun d : Γ.E ↦
        if Γ.src d = u ∧ Γ.tgt d = v then ρ (IsOrientation.orientedVoltage hO η d) else 0),
    Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e _ ↦ by simp [orientationSumEquiv])
    (Finset.sum_congr rfl fun e _ ↦ ?_)
  simp only [orientationSumEquiv, Equiv.coe_fn_mk, Sum.elim_inr, Γ.src_rev, Γ.tgt_rev, and_comm]
  split_ifs
  · rw [IsOrientation.orientedVoltage_rev, IsOrientation.orientedVoltage_coe, ρ.map_neg_eq_conj]
  · rfl

/-- At `ρ = 1`, `twistedAdjMatrix Γ` equals the integer adjacency matrix coerced to `ℂ`. -/
@[simp, grind =]
theorem twistedAdjMatrix_one [Finite Γ.E] :
    twistedAdjMatrix Γ hO η 1 = (adjMatrixInt Γ).map (Int.cast : ℤ → ℂ) := by
  classical
  let _ : Fintype Γ.E := Fintype.ofFinite Γ.E; let _ : Fintype O := Fintype.ofFinite O
  apply Matrix.ext; intro u v
  rw [twistedAdjMatrix_apply Γ hO η 1 u v, Matrix.map_apply, adjMatrixInt_apply,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Int.cast_natCast,
    Nat.cast_sum]
  simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_filter, Finset.sum_filter, ← (orientationSumEquiv Γ hO).sum_comp
    (fun d : Γ.E ↦ if Γ.src d = u ∧ Γ.tgt d = v then (1 : ℂ) else 0), Fintype.sum_sum_type]
  simp [orientationSumEquiv, Γ.src_rev, Γ.tgt_rev, and_comm]

/-- The `ρ`-twisted adjacency matrix is Hermitian: `(A_ρ)ᴴ = A_ρ`. -/
theorem twistedAdjMatrix_isHermitian [Finite Γ.E] [Finite G] :
    (twistedAdjMatrix Γ hO η ρ)ᴴ = twistedAdjMatrix Γ hO η ρ := by
  classical
  let _ : Fintype Γ.E := Fintype.ofFinite Γ.E
  let revEquiv : Γ.E ≃ Γ.E := ⟨Γ.rev, Γ.rev, Γ.rev_rev, Γ.rev_rev⟩
  apply Matrix.ext; intro u v
  rw [Matrix.conjTranspose_apply, twistedAdjMatrix_apply_eq_sum_darts Γ hO η ρ v u,
    twistedAdjMatrix_apply_eq_sum_darts Γ hO η ρ u v, Finset.sum_filter, Finset.sum_filter,
    star_sum, ← revEquiv.sum_comp]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [revEquiv, Equiv.coe_fn_mk, Γ.src_rev, Γ.tgt_rev, and_comm]
  split_ifs <;> simp [IsOrientation.orientedVoltage_rev, ρ.map_neg_eq_conj]

/-- The three-term Artin--Ihara vertex-determinant polynomial `det (I - X A_ρ + X^2 (Q - I))`. -/
noncomputable def twistedBassMatrixDetPoly [Finite Γ.V] [Finite Γ.E] : Polynomial ℂ := by
  classical
  let _ := hO; let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  exact (1 - (X : Polynomial ℂ) • (twistedAdjMatrix Γ hO η ρ).map C +
    (X ^ 2 : Polynomial ℂ) • (((valencyMatrixInt Γ).map (Int.cast : ℤ → ℂ)).map C - 1)).det

/-- Explicit determinant formula for `PaperLib.HarmonicCover.twistedBassMatrixDetPoly`. -/
theorem twistedBassMatrixDetPoly_eq [Fintype Γ.V] [DecidableEq Γ.V] [Finite Γ.E] :
    twistedBassMatrixDetPoly Γ hO η ρ =
      (1 - (X : Polynomial ℂ) • (twistedAdjMatrix Γ hO η ρ).map C +
        (X ^ 2 : Polynomial ℂ) •
          (((valencyMatrixInt Γ).map (Int.cast : ℤ → ℂ)).map C - 1)).det := by
  classical
  dsimp only [twistedBassMatrixDetPoly]
  rw [Subsingleton.elim (Fintype.ofFinite Γ.V) ‹Fintype Γ.V›]; congr 1; apply Matrix.ext
  intro u v; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases huv : u = v <;> simp [huv]

private lemma det_bass_map {R S : Type*} [Fintype Γ.V] [DecidableEq Γ.V] [CommRing R] [CommRing S]
    (φ : R →+* S) (x : R) (A Q : Matrix Γ.V Γ.V R) :
    φ (1 - x • A + x ^ 2 • (Q - 1)).det = (1 - φ x • A.map φ + φ x ^ 2 • (Q.map φ - 1)).det := by
  rw [RingHom.map_det]; congr 1; apply Matrix.ext; intro u v
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_add, map_sub, map_mul, map_pow]
  split_ifs <;> simp

/-- At `ρ = 1`, `twistedBassMatrixDetPoly Γ` is `Γ.bassMatrixDetPoly` over `ℂ`. -/
@[simp, grind =]
theorem twistedBassMatrixDetPoly_one [Finite Γ.V] [Finite Γ.E] :
    twistedBassMatrixDetPoly Γ hO η 1 = Γ.bassMatrixDetPoly.map (Int.castRingHom ℂ) := by
  classical
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  rw [twistedBassMatrixDetPoly_eq Γ hO η 1, Γ.bassMatrixDetPoly_eq,
    ← Polynomial.coe_mapRingHom, det_bass_map, twistedAdjMatrix_one Γ hO η]
  congr 1; ext u v; simp [Polynomial.coe_mapRingHom]

private lemma det_one_sub_X_twistedRevMatrix [Fintype Γ.E] [DecidableEq Γ.E] [Fintype Γ.Edge] :
    (1 - (X : Polynomial ℂ) • Matrix.of (fun e f : Γ.E ↦
      if f = Γ.rev e then C (ρ (IsOrientation.orientedVoltage hO η e)) else 0)).det =
      (1 - X ^ 2) ^ Fintype.card Γ.Edge := by
  classical
  let χ : Γ.E → Polynomial ℂ := fun e ↦ C (ρ (IsOrientation.orientedVoltage hO η e))
  have hχ_rev : ∀ e : Γ.E, χ e * χ (Γ.rev e) = 1 := fun e ↦ by
    dsimp [χ]; rw [← map_mul, IsOrientation.orientedVoltage_rev, ← AddChar.map_add_eq_mul,
      add_neg_cancel, AddChar.map_zero_eq_one, map_one]
  let rep : Γ.Edge → Γ.E := fun q ↦ Classical.choose (Γ.edge_surjective q)
  have hrep : ∀ q, Γ.edge (rep q) = q := fun q ↦ Classical.choose_spec (Γ.edge_surjective q)
  let eqv : Bool × Γ.Edge ≃ Γ.E := Equiv.ofBijective
    (fun bq ↦ if bq.1 then rep bq.2 else Γ.rev (rep bq.2))
    ⟨fun ⟨b₁, q₁⟩ ⟨b₂, q₂⟩ h ↦ by
      have hq : q₁ = q₂ := by
        have hed := congrArg Γ.edge h; cases b₁ <;> cases b₂ <;> simpa [Γ.edge_rev, hrep] using hed
      subst hq; cases b₁ <;> cases b₂ <;> first | rfl | exact False.elim (Γ.rev_ne _ h) |
        exact False.elim (Γ.rev_ne _ h.symm),
    fun e ↦ by
      rcases (Γ.edge_eq_iff (rep (Γ.edge e)) e).mp (hrep (Γ.edge e)) with h | h
      · exact ⟨(true, Γ.edge e), h⟩
      · exact ⟨(false, Γ.edge e), (congrArg Γ.rev h).trans (Γ.rev_rev e)⟩⟩
  have heqv_inj : ∀ {x y}, eqv x = eqv y ↔ x = y := fun {_ _} ↦ eqv.injective.eq_iff
  have hrev_eqv : ∀ b q, Γ.rev (eqv (b, q)) = eqv (!b, q) := fun b q ↦ by
    change Γ.rev (if b then rep q else Γ.rev (rep q)) = if !b then rep q else Γ.rev (rep q)
    cases b <;> simp [Γ.rev_rev]
  let block : Γ.Edge → Matrix Bool Bool (Polynomial ℂ) := fun q ↦
    Matrix.of fun b₁ b₂ ↦ if b₁ = b₂ then 1 else -X * χ (eqv (b₁, q))
  have hsub : (1 - (X : Polynomial ℂ) •
      Matrix.of (fun e f ↦ if f = Γ.rev e then χ e else 0)).submatrix eqv eqv =
      Matrix.blockDiagonal block := by
    apply Matrix.ext; rintro ⟨b₁, q₁⟩ ⟨b₂, q₂⟩
    dsimp [block, Matrix.blockDiagonal, Matrix.blockDiag_apply]
    by_cases hq : q₁ = q₂
    · subst hq; cases b₁ <;> cases b₂ <;> simp [hrev_eqv, heqv_inj, neg_mul]
    · simp [heqv_inj, hq, show eqv (b₂, q₂) ≠ Γ.rev (eqv (b₁, q₁)) by
        rw [hrev_eqv]; simp [heqv_inj, Ne.symm hq]]
  have hdet2 : ∀ q : Γ.Edge, (block q).det = 1 - X ^ 2 := fun q ↦ by
    let e2 : Fin 2 ≃ Bool := ⟨fun i ↦ i.1 == 1, fun b ↦ if b then 1 else 0,
      fun i ↦ by fin_cases i <;> rfl, fun b ↦ by cases b <;> rfl⟩
    rw [← Matrix.det_submatrix_equiv_self e2, Matrix.det_fin_two]; dsimp [block, e2]
    rw [show eqv (false, q) = Γ.rev (eqv (true, q)) from (hrev_eqv true q).symm]
    linear_combination -X ^ 2 * hχ_rev (eqv (true, q))
  rw [← Matrix.det_submatrix_equiv_self eqv, hsub, Matrix.det_blockDiagonal]; simp [hdet2]

private lemma matrix_map_c_smul_sub_mul {p q R S : Type*} [DecidableEq p]
    [Fintype q] [CommRing R] [CommRing S] (φ : R →+* S) (c : R)
    (M : Matrix p q R) (N : Matrix q p R) :
    (c • (1 : Matrix p p R) - M * N).map φ = φ c • 1 - M.map φ * N.map φ := by
  apply Matrix.ext; intro i j
  rw [Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, map_mul, RingHom.map_matrix_mul M N i j φ, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]; by_cases hij : i = j <;> simp [hij]

private lemma det_poly_c_smul_sub_mul_comm {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {c : Polynomial ℂ} (hc : c ≠ 0)
    (A : Matrix m n (Polynomial ℂ)) (B : Matrix n m (Polynomial ℂ)) :
    c ^ Fintype.card n * (c • (1 : Matrix m m (Polynomial ℂ)) - A * B).det =
      c ^ Fintype.card m * (c • (1 : Matrix n n (Polynomial ℂ)) - B * A).det := by
  let φ := algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ))
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  have hcK : φ c ≠ 0 := fun h0 ↦ hc (hφ (h0.trans (map_zero φ).symm))
  apply hφ; simp only [map_mul, map_pow, RingHom.map_det, RingHom.mapMatrix_apply]
  rw [congrArg Matrix.det (matrix_map_c_smul_sub_mul φ c A B),
    congrArg Matrix.det (matrix_map_c_smul_sub_mul φ c B A),
    show φ c • (1 : Matrix m m _) - A.map φ * B.map φ =
        φ c • (1 - ((φ c)⁻¹ • A.map φ) * B.map φ) by
      rw [smul_sub, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hcK, one_smul],
    show φ c • (1 : Matrix n n _) - B.map φ * A.map φ =
        φ c • (1 - B.map φ * ((φ c)⁻¹ • A.map φ)) by
      rw [smul_sub, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hcK, one_smul],
    Matrix.det_smul, Matrix.det_smul, Matrix.det_one_sub_mul_comm ((φ c)⁻¹ • A.map φ) (B.map φ)]
  ring

/-- **Bass--Hashimoto Three-Term Determinant Formula (`ℂ[X]` form)**:
`(1 - X^2)^{|V|} L(X, η, ρ)⁻¹ = (1 - X^2)^{|Edge|} det (I - X A_ρ + X^2 (Q - I))`. -/
theorem iharaArtinLInvPoly_bass [Fintype Γ.V] [DecidableEq Γ.V] [Finite Γ.E] [Finite G] :
    (1 - X ^ 2) ^ Nat.card Γ.V * iharaArtinLInvPoly Γ hO η ρ =
      (1 - X ^ 2) ^ Nat.card Γ.Edge *
        (1 - (X : Polynomial ℂ) • (twistedAdjMatrix Γ hO η ρ).map C +
          (X ^ 2 : Polynomial ℂ) •
            (((valencyMatrixInt Γ).map (Int.cast : ℤ → ℂ)).map C - 1)).det := by
  classical
  have _ : Finite Γ.Edge := Finite.of_surjective Γ.edge Γ.edge_surjective
  let _ : Fintype Γ.E := Fintype.ofFinite Γ.E; let _ : Fintype Γ.Edge := Fintype.ofFinite Γ.Edge
  rw [Nat.card_eq_fintype_card (α := Γ.V), Nat.card_eq_fintype_card (α := Γ.Edge)]
  let χ : Γ.E → Polynomial ℂ := fun e ↦ C (ρ (IsOrientation.orientedVoltage hO η e))
  have hχ_rev : ∀ e : Γ.E, χ e * χ (Γ.rev e) = 1 := fun e ↦ by
    dsimp [χ]; rw [← map_mul, IsOrientation.orientedVoltage_rev, ← AddChar.map_add_eq_mul,
      add_neg_cancel, AddChar.map_zero_eq_one, map_one]
  let A₁ : Matrix Γ.E Γ.V (Polynomial ℂ) := Matrix.of fun e v ↦ if Γ.tgt e = v then χ e else 0
  let B₁ : Matrix Γ.V Γ.E (Polynomial ℂ) := Matrix.of fun v e ↦ if Γ.src e = v then 1 else 0
  let J_ρ : Matrix Γ.E Γ.E (Polynomial ℂ) := Matrix.of fun e f ↦ if f = Γ.rev e then χ e else 0
  let W_ρ : Matrix Γ.E Γ.E (Polynomial ℂ) :=
    Matrix.of fun e f ↦ if Γ.tgt e = Γ.src f ∧ f ≠ Γ.rev e then χ e else 0
  let c : Polynomial ℂ := 1 - X ^ 2
  let M_V : Matrix Γ.V Γ.V (Polynomial ℂ) :=
    1 - (X : Polynomial ℂ) • (twistedAdjMatrix Γ hO η ρ).map C +
      (X ^ 2 : Polynomial ℂ) • (((valencyMatrixInt Γ).map (Int.cast : ℤ → ℂ)).map C - 1)
  have hihara_eq : iharaArtinLInvPoly Γ hO η ρ = (1 - (X : Polynomial ℂ) • W_ρ).det := by
    rw [iharaArtinLInvPoly_def, Γ.edgeZetaInv_eq]; congr 1; apply Matrix.ext; intro e f
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      hashimotoMatrix_apply, W_ρ, χ, Matrix.of_apply]; split_ifs <;> ring
  have hWJ : W_ρ + J_ρ = A₁ * B₁ := by
    apply Matrix.ext; intro e f
    simp only [Matrix.add_apply, Matrix.mul_apply, W_ρ, J_ρ, A₁, B₁, Matrix.of_apply]
    rw [Finset.sum_eq_single (Γ.tgt e) (fun v _ hv ↦ by simp [hv.symm]) (by simp)]
    by_cases hrev : f = Γ.rev e; · subst hrev; rw [Γ.src_rev]; simp
    · by_cases ht : Γ.tgt e = Γ.src f <;> simp [hrev, ht, Ne.symm]
  have hJJ : J_ρ * J_ρ = 1 := by
    apply Matrix.ext; intro e f
    simp only [Matrix.mul_apply, Matrix.one_apply, J_ρ, Matrix.of_apply]
    rw [Finset.sum_eq_single (Γ.rev e) (fun g _ hg ↦ by simp [hg]) (by simp)]
    by_cases hf : e = f; · subst hf; simp [Γ.rev_rev, hχ_rev]
    · simp [Γ.rev_rev, hf, Ne.symm hf]
  have hBA : B₁ * A₁ = (twistedAdjMatrix Γ hO η ρ).map C := by
    apply Matrix.ext; intro u v; simp only [Matrix.mul_apply, B₁, A₁, Matrix.of_apply]
    rw [Matrix.map_apply, twistedAdjMatrix_apply_eq_sum_darts Γ hO η ρ u v, map_sum,
      Finset.sum_filter]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hs : Γ.src e = u <;> by_cases ht : Γ.tgt e = v <;> simp [hs, ht, χ]
  have hBJ : B₁ * J_ρ = Matrix.of fun u f ↦ if Γ.tgt f = u then χ (Γ.rev f) else 0 := by
    apply Matrix.ext; intro u f; simp only [Matrix.mul_apply, B₁, J_ρ, Matrix.of_apply]
    rw [Finset.sum_eq_single (Γ.rev f)
      (fun e _ he ↦ by simp [show f ≠ Γ.rev e from fun h ↦ he (by rw [h, Γ.rev_rev])]) (by simp)]
    simp [Γ.rev_rev, Γ.src_rev]
  have hBJA : B₁ * J_ρ * A₁ = ((valencyMatrixInt Γ).map (Int.cast : ℤ → ℂ)).map C := by
    rw [hBJ]; apply Matrix.ext; intro u v
    simp only [Matrix.mul_apply, A₁, Matrix.of_apply, Matrix.map_apply]
    by_cases huv : u = v
    · subst huv; rw [valencyMatrixInt_apply_self, Nat.card_eq_fintype_card, Int.cast_natCast,
        map_natCast, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum,
        ← (⟨Γ.rev, Γ.rev, Γ.rev_rev, Γ.rev_rev⟩ : Γ.E ≃ Γ.E).sum_comp]
      exact Finset.sum_congr rfl fun e _ ↦ by
        dsimp; by_cases hs : Γ.src e = u <;> simp [hs, Γ.tgt_rev, Γ.rev_rev, hχ_rev e]
    · rw [valencyMatrixInt_apply_of_ne Γ huv, Int.cast_zero, map_zero]
      exact Finset.sum_eq_zero fun f _ ↦ by by_cases ht : Γ.tgt f = u <;> simp [ht, huv]
  have hprod_E : (1 - (X : Polynomial ℂ) • W_ρ) * (1 - (X : Polynomial ℂ) • J_ρ) =
      c • 1 - ((X : Polynomial ℂ) • A₁) * (B₁ * (1 - (X : Polynomial ℂ) • J_ρ)) := by
    have hJ1 : J_ρ * (1 - (X : Polynomial ℂ) • J_ρ) = J_ρ - (X : Polynomial ℂ) • 1 := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hJJ]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, eq_sub_of_add_eq hWJ, Matrix.sub_mul,
      Matrix.mul_assoc, hJ1]; apply Matrix.ext; intro e f
    simp only [c, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.smul_mul,
      smul_eq_mul]; ring
  have hprod_V :
      c • 1 - (B₁ * (1 - (X : Polynomial ℂ) • J_ρ)) * ((X : Polynomial ℂ) • A₁) = M_V := by
    rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul,
      Matrix.smul_mul, smul_sub, smul_smul, ← sq, hBA, hBJA]; apply Matrix.ext; intro u v
    simp only [c, M_V, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]; ring
  have hc_ne : c ≠ 0 := fun h0 ↦ by have := congrArg (Polynomial.eval 0) h0; simp [c] at this
  have hcardE2 : Fintype.card Γ.E = 2 * Fintype.card Γ.Edge := by
    have := card_E_eq_two_mul_card_edge Γ
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
  have hdetE := congrArg Matrix.det hprod_E
  rw [Matrix.det_mul, det_one_sub_X_twistedRevMatrix Γ hO η ρ, ← hihara_eq, mul_comm] at hdetE
  have hcomm := det_poly_c_smul_sub_mul_comm hc_ne ((X : Polynomial ℂ) • A₁)
    (B₁ * (1 - (X : Polynomial ℂ) • J_ρ))
  rw [← hdetE, congrArg Matrix.det hprod_V, hcardE2, two_mul, pow_add] at hcomm
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card Γ.Edge) hc_ne); linear_combination hcomm

/-- `Finite`-assumption version of `iharaArtinLInvPoly_bass` via `twistedBassMatrixDetPoly`. -/
theorem iharaArtinLInvPoly_bass_finite [Finite Γ.V] [Finite Γ.E] [Finite G] :
    (1 - X ^ 2) ^ Nat.card Γ.V * iharaArtinLInvPoly Γ hO η ρ =
      (1 - X ^ 2) ^ Nat.card Γ.Edge * twistedBassMatrixDetPoly Γ hO η ρ := by
  classical
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  rw [twistedBassMatrixDetPoly_eq Γ hO η ρ]; exact iharaArtinLInvPoly_bass Γ hO η ρ

/-- **Bass--Hashimoto Three-Term Determinant Formula (`ℂ` form)**:
for connected `Γ` and `(s ≠ 1 ∧ s ≠ -1) ∨ 1 ≤ genus Γ`, evaluates `iharaArtinLInv` via `A_ρ`. -/
theorem iharaArtinLInv_bass [Fintype Γ.V] [DecidableEq Γ.V] [Finite Γ.E] [Finite G]
    (hConn : Γ.Connected) {s : ℂ} (hs : (s ≠ 1 ∧ s ≠ -1) ∨ 1 ≤ genus Γ) :
    iharaArtinLInv Γ hO η ρ s =
      (1 - s ^ 2) ^ ((genus Γ : ℤ) - 1) *
        (1 - s • twistedAdjMatrix Γ hO η ρ +
          s ^ 2 • ((valencyMatrixInt Γ).map (Int.cast : ℤ → ℂ) - 1)).det := by
  have hdet_map := det_bass_map Γ (Polynomial.aeval (R := ℂ) s).toRingHom X
    ((twistedAdjMatrix Γ hO η ρ).map C) (((valencyMatrixInt Γ).map (Int.cast : ℤ → ℂ)).map C)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X,
    show ∀ M : Matrix Γ.V Γ.V ℂ, (M.map C).map (Polynomial.aeval s) = M from
      fun M ↦ by ext u v; simp] at hdet_map
  have hgen := genus_add_card_V_eq Γ hConn
  rcases hs with ⟨hs1, hsm1⟩ | hg1
  · have hbass := congrArg (Polynomial.aeval s) (iharaArtinLInvPoly_bass Γ hO η ρ)
    simp only [map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X,
      ← iharaArtinLInv_eq_aeval Γ hO η ρ s, hdet_map] at hbass
    have h1s2 : 1 - s ^ 2 ≠ 0 := fun h0 ↦
      (mul_eq_zero.mp (by linear_combination -h0 : (s - 1) * (s + 1) = 0)).elim
        (fun h1 ↦ hs1 (sub_eq_zero.mp h1)) (fun h2 ↦ hsm1 (eq_neg_of_add_eq_zero_left h2))
    apply mul_left_cancel₀ (pow_ne_zero (Nat.card Γ.V) h1s2)
    rw [hbass, ← mul_assoc, ← zpow_natCast (1 - s ^ 2) (Nat.card Γ.V), ← zpow_add₀ h1s2,
      show (Nat.card Γ.V : ℤ) + ((genus Γ : ℤ) - 1) = (Nat.card Γ.Edge : ℤ) by omega, zpow_natCast]
  · have hpoly := iharaArtinLInvPoly_bass Γ hO η ρ
    rw [show Nat.card Γ.Edge = Nat.card Γ.V + (genus Γ - 1) by omega, pow_add, mul_assoc] at hpoly
    have hc_ne : (1 - X ^ 2 : Polynomial ℂ) ^ Nat.card Γ.V ≠ 0 :=
      pow_ne_zero _ fun h0 ↦ by have := congrArg (Polynomial.eval 0) h0; simp at this
    have hev := congrArg (Polynomial.aeval s) (mul_left_cancel₀ hc_ne hpoly)
    simp only [map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X,
      ← iharaArtinLInv_eq_aeval Γ hO η ρ s, hdet_map] at hev
    rw [show ((genus Γ : ℤ) - 1) = ((genus Γ - 1 : ℕ) : ℤ) by omega, zpow_natCast, hev]

end TwistedBassHashimoto

end PaperLib.HarmonicCover
