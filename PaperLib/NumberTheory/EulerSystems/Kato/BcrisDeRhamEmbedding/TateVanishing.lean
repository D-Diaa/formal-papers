/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.BcrisDeRhamEmbedding.AxSenTate

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.RingTheory.Perfectoid.PadicCyclotomicTower
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Surjectivity
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.Padics.AlgebraicClosure
import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.NumberTheory.Padics.Complex.RootsOfUnity

/-!
# Tate's Vanishing Theorem for $\mathbb{C}_p(i)$

Constructs a compatible system of primitive $p^n$-th roots of unity in $\overline{\mathbb{Q}}_p$,
computes $\|\zeta_{p^{k+1}} - 1\|^{p^k(p-1)} = p^{-1}$, establishes Tate's normalized trace
bounds along the cyclotomic tower $\mathbb{Q}_p(\mu_{p^\infty})$, and proves Tate's vanishing
theorem $H^0(G_{\mathbb{Q}_p}, \mathbb{C}_p(i)) = 0$ for every nonzero integer $i \in \mathbb{Z}$
(J. Tate, *Proc. Conf. Local Fields*, 1967).

All results are proved unconditionally under standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`).
-/

public section

noncomputable section

open Polynomial TauCeti
open scoped IntermediateField Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.BcrisDeRhamEmbedding

section TateVanishing

variable (p : ℕ) [hp : Fact p.Prime]

private lemma exists_compatible_prime_pow_roots :
    ∃ ζ : ℕ → PadicAlgCl p,
      ζ 0 = 1 ∧ (∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) ∧ (∀ n, ζ (n + 1) ^ p = ζ n) := by
  obtain ⟨ζ1, hζ1⟩ := PerfectoidField.exists_isPrimitiveRoot_padicAlgCl p hp.out.pos
  have hstep_pos : ∀ (n : ℕ) (z : PadicAlgCl p), 1 ≤ n → IsPrimitiveRoot z (p ^ n) →
      ∃ w : PadicAlgCl p, w ^ p = z ∧ IsPrimitiveRoot w (p ^ (n + 1)) := fun n z hn hz ↦ by
    have hdeg : (X ^ p - C z : (PadicAlgCl p)[X]).degree ≠ 0 := by
      have hpos : 0 < (X ^ p - C z : (PadicAlgCl p)[X]).natDegree := by
        rw [Polynomial.natDegree_X_pow_sub_C]; exact hp.out.pos
      exact (Polynomial.natDegree_pos_iff_degree_pos.mp hpos).ne'
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (X ^ p - C z) hdeg
    have hwp : w ^ p = z := sub_eq_zero.mp (by simpa using hw)
    refine ⟨w, hwp, ?_⟩
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by rw [pow_succ', pow_mul, hwp, hz.pow_eq_one], fun l hl ↦ ?_⟩
    have hzl : z ^ l = 1 := by rw [← hwp, ← pow_mul, mul_comm, pow_mul, hl, one_pow]
    have hpn_dvd : p ^ n ∣ l := hz.dvd_of_pow_eq_one l hzl
    have hp_dvd : p ∣ l := (dvd_pow_self p (by omega)).trans hpn_dvd
    rcases hp_dvd with ⟨m, rfl⟩
    have hzm : z ^ m = 1 := by rw [← hwp, ← pow_mul, hl]
    rw [pow_succ']; exact mul_dvd_mul_left p (hz.dvd_of_pow_eq_one m hzm)
  let build : (n : ℕ) → { z : PadicAlgCl p // IsPrimitiveRoot z (p ^ (n + 1)) } :=
    Nat.rec ⟨ζ1, by simpa using hζ1⟩ fun n prev ↦
      let ex := hstep_pos (n + 1) prev.1 (Nat.succ_pos n) prev.2
      ⟨ex.choose, ex.choose_spec.2⟩
  refine ⟨fun n ↦ match n with | 0 => 1 | k + 1 => (build k).1, rfl, fun n ↦ ?_, fun n ↦ ?_⟩
  · rcases n with _ | k
    · simp
    · exact (build k).2
  · rcases n with _ | k
    · exact hζ1.pow_eq_one
    · exact (hstep_pos (k + 1) (build k).1 (Nat.succ_pos k) (build k).2).choose_spec.1

/-- Chosen compatible system of primitive $p^n$-th roots of unity in $\overline{\mathbb{Q}}_p$. -/
def padicAlgClRoot (n : ℕ) : PadicAlgCl p :=
  (exists_compatible_prime_pow_roots p).choose n

theorem padicAlgClRoot_zero : padicAlgClRoot p 0 = 1 :=
  (exists_compatible_prime_pow_roots p).choose_spec.1

theorem isPrimitiveRoot_padicAlgClRoot (n : ℕ) :
    IsPrimitiveRoot (padicAlgClRoot p n) (p ^ n) :=
  (exists_compatible_prime_pow_roots p).choose_spec.2.1 n

theorem padicAlgClRoot_succ_pow (n : ℕ) :
    padicAlgClRoot p (n + 1) ^ p = padicAlgClRoot p n :=
  (exists_compatible_prime_pow_roots p).choose_spec.2.2 n

theorem padicAlgClRoot_gal_eq (g : Field.absoluteGaloisGroup ℚ_[p]) (n : ℕ) :
    g.toRingEquiv (padicAlgClRoot p n) =
      padicAlgClRoot p n ^
        (PadicInt.toZModPow n (localCyclotomicCharacter p ℚ_[p] g : ℤ_[p])).val := by
  have : ∀ i : ℕ, HasEnoughRootsOfUnity (AlgebraicClosure ℚ_[p]) (p ^ i) := fun i ↦ by
    have : NeZero ((p ^ i : ℕ) : AlgebraicClosure ℚ_[p]) :=
      ⟨Nat.cast_ne_zero.mpr (pow_ne_zero i hp.out.ne_zero)⟩
    infer_instance
  have hspec := cyclotomicCharacter.spec p (g.toRingEquiv) (padicAlgClRoot p n)
    ((isPrimitiveRoot_padicAlgClRoot p n).pow_eq_one)
  rw [← localCyclotomicCharacter_apply] at hspec
  simpa [ZMod.val_natCast] using hspec

private def cycField (n : ℕ) : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  IntermediateField.adjoin ℚ_[p] {padicAlgClRoot p n}

private lemma cycField_mono {m n : ℕ} (hmn : m ≤ n) : cycField p m ≤ cycField p n := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction t with
  | zero => exact le_refl _
  | succ t ih =>
    refine ih.trans ?_
    rw [cycField, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff,
      ← padicAlgClRoot_succ_pow p (m + t)]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ_[p] _) p

private lemma cycField_finrank (n : ℕ) :
    Module.finrank ℚ_[p] (cycField p n) = (p ^ n).totient := by
  have hirr := TauCeti.irreducible_cyclotomic_prime_pow_ratPadic p n
  have haev : Polynomial.aeval (padicAlgClRoot p n) (Polynomial.cyclotomic (p ^ n) ℚ_[p]) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact (Polynomial.isRoot_cyclotomic_iff_charZero (pow_pos hp.out.pos n)).mpr
      (isPrimitiveRoot_padicAlgClRoot p n)
  have hmin : minpoly ℚ_[p] (padicAlgClRoot p n) = Polynomial.cyclotomic (p ^ n) ℚ_[p] :=
    (minpoly.eq_of_irreducible_of_monic hirr haev (Polynomial.cyclotomic.monic (p ^ n) ℚ_[p])).symm
  rw [cycField, IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _), hmin,
    Polynomial.natDegree_cyclotomic]

theorem norm_padicAlgClRoot_sub_one_pow (k : ℕ) :
    ‖padicAlgClRoot p (k + 1) - 1‖ ^ (p ^ k * (p - 1)) = (p : ℝ)⁻¹ := by
  let ζ := padicAlgClRoot p (k + 1)
  have hζ : IsPrimitiveRoot ζ (p ^ (k + 1)) := isPrimitiveRoot_padicAlgClRoot p (k + 1)
  have heval1 :
      (Polynomial.cyclotomic (p ^ (k + 1)) (PadicAlgCl p)).eval 1 = (p : PadicAlgCl p) := by
    rw [Polynomial.eval_one_cyclotomic_prime_pow]
  have hsplits : (Polynomial.cyclotomic (p ^ (k + 1)) (PadicAlgCl p)).Splits :=
    IsAlgClosed.splits _
  have hmon : (Polynomial.cyclotomic (p ^ (k + 1)) (PadicAlgCl p)).Monic :=
    Polynomial.cyclotomic.monic _ _
  have hprod : Polynomial.cyclotomic (p ^ (k + 1)) (PadicAlgCl p) =
      ((Polynomial.cyclotomic (p ^ (k + 1)) (PadicAlgCl p)).roots.map
        (fun r ↦ X - C r)).prod :=
    hsplits.eq_prod_roots_of_monic hmon
  have hroots_norm : ∀ r ∈ (Polynomial.cyclotomic (p ^ (k + 1)) (PadicAlgCl p)).roots,
      ‖1 - r‖ = ‖ζ - 1‖ := fun r hr ↦ by
    have hroot : Polynomial.IsRoot (Polynomial.cyclotomic (p ^ (k + 1)) (PadicAlgCl p)) r :=
      (Polynomial.mem_roots hmon.ne_zero).mp hr
    have hirr := TauCeti.irreducible_cyclotomic_prime_pow_ratPadic p (k + 1)
    have hminζ : minpoly ℚ_[p] ζ = Polynomial.cyclotomic (p ^ (k + 1)) ℚ_[p] :=
      (minpoly.eq_of_irreducible_of_monic hirr (by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
        exact (Polynomial.isRoot_cyclotomic_iff_charZero (pow_pos hp.out.pos _)).mpr hζ)
        (Polynomial.cyclotomic.monic _ _)).symm
    have hminr : minpoly ℚ_[p] r = Polynomial.cyclotomic (p ^ (k + 1)) ℚ_[p] :=
      (minpoly.eq_of_irreducible_of_monic hirr (by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
        exact hroot) (Polynomial.cyclotomic.monic _ _)).symm
    let pbζ := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) ζ)
    let pbr := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) r)
    have hmin_pb : minpoly ℚ_[p] pbζ.gen = minpoly ℚ_[p] pbr.gen := by
      rw [← minpoly.algHom_eq ℚ_[p]⟮ζ⟯.val ℚ_[p]⟮ζ⟯.val.injective,
        ← minpoly.algHom_eq ℚ_[p]⟮r⟯.val ℚ_[p]⟮r⟯.val.injective]
      change minpoly ℚ_[p] ζ = minpoly ℚ_[p] r
      rw [hminζ, hminr]
    let e1 : ℚ_[p]⟮ζ⟯ ≃ₐ[ℚ_[p]] ℚ_[p]⟮r⟯ := pbζ.equivOfMinpoly pbr hmin_pb
    have he1_ζ : (e1 ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ_[p] ζ⟩ : PadicAlgCl p) = r :=
      congrArg Subtype.val (PowerBasis.equivOfMinpoly_gen pbζ pbr hmin_pb)
    let σ : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p]) := e1.liftNormal (AlgebraicClosure ℚ_[p])
    have hσζ : σ ζ = r := by
      have h1 := e1.liftNormal_commutes (AlgebraicClosure ℚ_[p])
        ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ_[p] ζ⟩
      simpa [he1_ζ] using h1
    have hsub : σ (ζ - 1) = r - 1 := by rw [map_sub, hσζ, map_one]
    rw [norm_sub_rev, ← hsub, AlgEquiv.norm_apply]
  have hcard : (Polynomial.cyclotomic (p ^ (k + 1)) (PadicAlgCl p)).roots.card =
      p ^ k * (p - 1) := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits, Polynomial.natDegree_cyclotomic,
      Nat.totient_prime_pow hp.out (Nat.succ_pos k), Nat.succ_sub_one]
  have hp_norm : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
    rw [← PadicComplex.norm_extends, PadicComplex.coe_eq, map_natCast, PadicComplex.norm_p]
  have hnorm_mprod : ∀ t : Multiset (PadicAlgCl p), ‖t.prod‖ = (t.map norm).prod := fun t ↦ by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a s ih => rw [Multiset.prod_cons, norm_mul, ih, Multiset.map_cons, Multiset.prod_cons]
  have hev_prod := congrArg (fun P : (PadicAlgCl p)[X] ↦ ‖P.eval 1‖) hprod
  rw [heval1, hp_norm, Polynomial.eval_multiset_prod, hnorm_mprod, Multiset.map_map,
    Multiset.map_map] at hev_prod
  have hconst : ((Polynomial.cyclotomic (p ^ (k + 1)) (PadicAlgCl p)).roots.map
      (fun r ↦ ‖(X - C r).eval 1‖)).prod = ‖ζ - 1‖ ^ (p ^ k * (p - 1)) := by
    have hmap : ((Polynomial.cyclotomic (p ^ (k + 1)) (PadicAlgCl p)).roots.map
        (fun r ↦ ‖(X - C r).eval 1‖)) =
        (Polynomial.cyclotomic (p ^ (k + 1)) (PadicAlgCl p)).roots.map (fun _ ↦ ‖ζ - 1‖) :=
      Multiset.map_congr rfl fun r hr ↦ by simpa using hroots_norm r hr
    rw [hmap, Multiset.map_const', Multiset.prod_replicate, hcard]
  exact hconst.symm.trans hev_prod.symm

private lemma cycField_step_finrank (n : ℕ) (hn : 1 ≤ n) :
    let : Algebra (cycField p n) (cycField p (n + 1)) :=
      (Subfield.inclusion (cycField_mono p (Nat.le_succ n))).toAlgebra
    Module.finrank (cycField p n) (cycField p (n + 1)) = p := by
  intro _
  let K := cycField p n
  let L := cycField p (n + 1)
  have : IsScalarTower ℚ_[p] K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional ℚ_[p] K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have _ : FiniteDimensional ℚ_[p] L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have _ : FiniteDimensional K L := FiniteDimensional.right ℚ_[p] K L
  have hmul := Module.finrank_mul_finrank ℚ_[p] K L
  rw [cycField_finrank p n, cycField_finrank p (n + 1),
    Nat.totient_prime_pow hp.out (by omega : 0 < n),
    Nat.totient_prime_pow hp.out (Nat.succ_pos n), Nat.succ_sub_one] at hmul
  have hpow : p ^ n * (p - 1) = (p ^ (n - 1) * (p - 1)) * p := by
    have : p ^ n = p ^ (n - 1) * p := by conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    rw [this]; ring
  have hpos : 0 < p ^ (n - 1) * (p - 1) :=
    mul_pos (pow_pos hp.out.pos _) (by have := hp.out.one_lt; omega)
  exact Nat.eq_of_mul_eq_mul_left hpos (by linarith)

private lemma cycField_step_trace_pow (n : ℕ) (hn : 1 ≤ n) :
    let : Algebra (cycField p n) (cycField p (n + 1)) :=
      (Subfield.inclusion (cycField_mono p (Nat.le_succ n))).toAlgebra
    ∀ r : ℕ, 1 ≤ r → r < p →
      Algebra.trace (cycField p n) (cycField p (n + 1))
        ((⟨padicAlgClRoot p (n + 1), IntermediateField.mem_adjoin_simple_self ℚ_[p] _⟩ :
          cycField p (n + 1)) ^ r) = 0 := by
  intro _ r hr1 hrp
  let K := cycField p n
  let L := cycField p (n + 1)
  have : IsScalarTower ℚ_[p] K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional ℚ_[p] K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have _ : FiniteDimensional ℚ_[p] L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have _ : FiniteDimensional K L := FiniteDimensional.right ℚ_[p] K L
  have hfr : Module.finrank K L = p := cycField_step_finrank p n hn
  let ζL : L := ⟨padicAlgClRoot p (n + 1), IntermediateField.mem_adjoin_simple_self ℚ_[p] _⟩
  let ζK : K := ⟨padicAlgClRoot p n, IntermediateField.mem_adjoin_simple_self ℚ_[p] _⟩
  have hζ_pow : ζL ^ p = algebraMap K L ζK := Subtype.ext (padicAlgClRoot_succ_pow p n)
  have hL_top : K⟮ζL⟯ = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : (y : PadicAlgCl p) ∈
        IntermediateField.adjoin ℚ_[p] {padicAlgClRoot p (n + 1)} := y.2
    rw [IntermediateField.mem_adjoin_simple_iff] at hy
    rcases hy with ⟨f, g, hfg⟩
    rw [IntermediateField.mem_adjoin_simple_iff]
    refine ⟨f.map (algebraMap ℚ_[p] K), g.map (algebraMap ℚ_[p] K), Subtype.ext ?_⟩
    rw [IntermediateField.coe_div]
    have hev : ∀ q : ℚ_[p][X],
        ((Polynomial.aeval ζL (q.map (algebraMap ℚ_[p] K)) : L) : PadicAlgCl p) =
          Polynomial.aeval (padicAlgClRoot p (n + 1)) q := fun q ↦ by
      rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def, Polynomial.aeval_def]
      exact Polynomial.hom_eval₂ q (algebraMap ℚ_[p] L) L.val.toRingHom ζL
    rw [hev f, hev g]; exact hfg
  let pb : PowerBasis K L :=
    (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral ζL)).map
      (IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hL_top.symm)).symm
  have hpb_gen : pb.gen = ζL := by simp [pb]
  have hpb_dim : pb.dim = p := by have := pb.finrank; omega
  rw [Algebra.trace_eq_matrix_trace pb.basis, Matrix.trace]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi : (i : ℕ) < pb.dim := i.2
  have hbi : pb.basis i = ζL ^ (i : ℕ) := by rw [pb.basis_eq_pow, hpb_gen]
  have hmul_eq : ζL ^ r * pb.basis i =
      if hlt : (i : ℕ) + r < p then pb.basis ⟨(i : ℕ) + r, by omega⟩
      else ζK • pb.basis ⟨(i : ℕ) + r - p, by omega⟩ := by
    rw [hbi, ← pow_add, add_comm r (i : ℕ)]
    split_ifs with hlt
    · rw [pb.basis_eq_pow, hpb_gen]
    · have hge : p ≤ (i : ℕ) + r := Nat.not_lt.mp hlt
      rw [pb.basis_eq_pow, hpb_gen, Algebra.smul_def, ← hζ_pow, ← pow_add,
        add_comm p, Nat.sub_add_cancel hge]
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  change (pb.basis.repr (ζL ^ r * pb.basis i)) i = 0
  rw [hmul_eq]
  split_ifs with hlt
  · have hne : (⟨(i : ℕ) + r, by omega⟩ : Fin pb.dim) ≠ i := fun heq ↦ by
      have hval : (i : ℕ) + r = (i : ℕ) := congrArg Fin.val heq
      omega
    rw [pb.basis.repr_self, Finsupp.single_apply]; simp only [hne, ↓reduceIte]
  · have hne : (⟨(i : ℕ) + r - p, by omega⟩ : Fin pb.dim) ≠ i := fun heq ↦ by
      have hval : (i : ℕ) + r - p = (i : ℕ) := congrArg Fin.val heq
      omega
    rw [map_smul, pb.basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    simp only [hne, ↓reduceIte, smul_zero]

private lemma cycField_step_trace_pi (n : ℕ) (hn : 1 ≤ n) :
    let : Algebra (cycField p n) (cycField p (n + 1)) :=
      (Subfield.inclusion (cycField_mono p (Nat.le_succ n))).toAlgebra
    ∀ j : ℕ, j < p →
      Algebra.trace (cycField p n) (cycField p (n + 1))
        ((⟨padicAlgClRoot p (n + 1), IntermediateField.mem_adjoin_simple_self ℚ_[p] _⟩ - 1) ^ j) =
        ((-1 : cycField p n) ^ j) * (p : cycField p n) := by
  intro _ j hjp
  let K := cycField p n
  let L := cycField p (n + 1)
  have hfr : Module.finrank K L = p := cycField_step_finrank p n hn
  let ζL : L := ⟨padicAlgClRoot p (n + 1), IntermediateField.mem_adjoin_simple_self ℚ_[p] _⟩
  let πL : L := ζL - 1
  have htr_one : Algebra.trace K L (1 : L) = (p : K) := by
    rw [show (1 : L) = algebraMap K L 1 from (map_one _).symm, Algebra.trace_algebraMap, hfr]
    simp
  change Algebra.trace K L (πL ^ j) = ((-1 : K) ^ j) * (p : K)
  have hbin : πL ^ j = ∑ r ∈ Finset.range (j + 1),
      (j.choose r : K) • ((-1 : K) ^ (j - r) • ζL ^ r) := by
    rw [show πL = ζL + (-1 : L) from sub_eq_add_neg ζL 1, add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_pow, map_neg, map_one, map_natCast]; ring
  rw [hbin, map_sum]
  have hsplit : Finset.range (j + 1) = insert 0 ((Finset.range (j + 1)).erase 0) :=
    (Finset.insert_erase (Finset.mem_range.mpr (Nat.succ_pos j))).symm
  rw [hsplit, Finset.sum_insert (Finset.notMem_erase 0 _)]
  have hrest : ∑ r ∈ (Finset.range (j + 1)).erase 0,
      Algebra.trace K L ((j.choose r : K) • ((-1 : K) ^ (j - r) • ζL ^ r)) = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
      have hrlt : r < p := by
        have := Finset.mem_range.mp (Finset.mem_erase.mp hr).2; omega
      rw [map_smul, map_smul, cycField_step_trace_pow p n hn r (Nat.pos_of_ne_zero hr0) hrlt,
        smul_zero, smul_zero]
  rw [hrest, add_zero, map_smul, map_smul, pow_zero, htr_one]
  simp

private lemma cycField_step_norm_orth (n : ℕ) (hn : 1 ≤ n) (c : Fin p → cycField p n) :
    ‖∑ j : Fin p, (c j : PadicAlgCl p) * (padicAlgClRoot p (n + 1) - 1) ^ (j : ℕ)‖ =
      Finset.univ.sup' ⟨⟨0, hp.out.pos⟩, Finset.mem_univ _⟩
        (fun j ↦ ‖(c j : PadicAlgCl p)‖ * ‖padicAlgClRoot p (n + 1) - 1‖ ^ (j : ℕ)) := by
  let K := cycField p n
  let π : PadicAlgCl p := padicAlgClRoot p (n + 1) - 1
  have hK_norm : ∀ b : K, b ≠ 0 →
      ∃ r : ℤ, ‖(b : PadicAlgCl p)‖ ^ (p ^ (n - 1) * (p - 1)) = (p : ℝ) ^ r := by
    intro b hb
    have hstep := (PerfectoidField.full_cyclotomic_tower_step (p := p) (m := 1) le_rfl
      (fun h ↦ hp.out.not_dvd_one h) (n - 1) IsPrimitiveRoot.one
      (by rw [Nat.sub_add_cancel hn]; exact isPrimitiveRoot_padicAlgClRoot p n)).1
    have hK_le : K ≤
        IntermediateField.adjoin ℚ_[p] ({1, padicAlgClRoot p n} : Set (PadicAlgCl p)) := by
      dsimp only [K, cycField]
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact IntermediateField.subset_adjoin _ _ (Or.inr rfl)
    exact hstep ⟨b.1, hK_le b.2⟩ fun h0 ↦
      hb (Subtype.ext (show (b : PadicAlgCl p) = 0 from congrArg Subtype.val h0))
  have hπ_pow : ‖π‖ ^ (p ^ n * (p - 1)) = (p : ℝ)⁻¹ :=
    norm_padicAlgClRoot_sub_one_pow p n
  have hp_gt1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hinj : ∀ i ∈ (Finset.univ : Finset (Fin p)), ∀ j ∈ (Finset.univ : Finset (Fin p)),
      (c i : PadicAlgCl p) * π ^ (i : ℕ) ≠ 0 → (c j : PadicAlgCl p) * π ^ (j : ℕ) ≠ 0 →
      ‖(c i : PadicAlgCl p) * π ^ (i : ℕ)‖ = ‖(c j : PadicAlgCl p) * π ^ (j : ℕ)‖ → i = j := by
    intro i _ j _ hfi hfj heq
    have hci : c i ≠ 0 := fun h0 ↦ hfi (by simp [h0])
    have hcj : c j ≠ 0 := fun h0 ↦ hfj (by simp [h0])
    obtain ⟨ri, hri⟩ := hK_norm (c i) hci
    obtain ⟨rj, hrj⟩ := hK_norm (c j) hcj
    let e0 : ℕ := p ^ n * (p - 1)
    have he0 : e0 = (p ^ (n - 1) * (p - 1)) * p := by
      dsimp only [e0]
      have : p ^ n = p ^ (n - 1) * p := by conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
      rw [this]; ring
    have hpow := congrArg (· ^ e0) heq
    have hci_e0 : ‖(c i : PadicAlgCl p)‖ ^ e0 = (p : ℝ) ^ (ri * (p : ℤ)) := by
      rw [he0, pow_mul, hri, ← zpow_natCast ((p : ℝ) ^ ri) p, ← zpow_mul]
    have hcj_e0 : ‖(c j : PadicAlgCl p)‖ ^ e0 = (p : ℝ) ^ (rj * (p : ℤ)) := by
      rw [he0, pow_mul, hrj, ← zpow_natCast ((p : ℝ) ^ rj) p, ← zpow_mul]
    rw [norm_mul, norm_pow, mul_pow, hci_e0, ← pow_mul, mul_comm (i : ℕ) e0, pow_mul, hπ_pow,
      inv_pow, ← zpow_natCast (p : ℝ) (i : ℕ), ← zpow_neg,
      ← zpow_add₀ (by positivity : (p : ℝ) ≠ 0)] at hpow
    rw [norm_mul, norm_pow, mul_pow, hcj_e0, ← pow_mul, mul_comm (j : ℕ) e0, pow_mul, hπ_pow,
      inv_pow, ← zpow_natCast (p : ℝ) (j : ℕ), ← zpow_neg,
      ← zpow_add₀ (by positivity : (p : ℝ) ≠ 0)] at hpow
    have hexp : ri * (p : ℤ) + -(i : ℤ) = rj * (p : ℤ) + -(j : ℤ) :=
      zpow_right_injective₀ (by positivity) hp_gt1.ne' hpow
    have hmod : (i : ℤ) ≡ (j : ℤ) [ZMOD (p : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨rj - ri, by linarith⟩
    have hij : (i : ℕ) = (j : ℕ) := by
      have h1 : (i : ℤ) % (p : ℤ) = (j : ℤ) % (p : ℤ) := hmod
      rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr i.2),
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr j.2)] at h1
      exact_mod_cast h1
    exact Fin.ext hij
  have hsum_sup : ∀ (s : Finset (Fin p)) (hs : s.Nonempty),
      ‖∑ j ∈ s, (c j : PadicAlgCl p) * π ^ (j : ℕ)‖ =
        s.sup' hs (fun j ↦ ‖(c j : PadicAlgCl p) * π ^ (j : ℕ)‖) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
    | cons a t hat ih =>
      intro _
      rcases t.eq_empty_or_nonempty with rfl | ht
      · rw [Finset.sum_cons, Finset.sum_empty, add_zero]
        change _ = ({a} : Finset (Fin p)).sup' _ _
        rw [Finset.sup'_singleton]
      · rw [Finset.sum_cons, Finset.sup'_cons ht]
        by_cases hfa : (c a : PadicAlgCl p) * π ^ (a : ℕ) = 0
        · rw [hfa, zero_add, norm_zero, ih ht, max_eq_right
            (le_trans (norm_nonneg _) (Finset.le_sup'
              (f := fun j ↦ ‖(c j : PadicAlgCl p) * π ^ (j : ℕ)‖) ht.choose_spec))]
        · by_cases hft : ∑ j ∈ t, (c j : PadicAlgCl p) * π ^ (j : ℕ) = 0
          · rw [hft, add_zero]
            have h0 : t.sup' ht (fun j ↦ ‖(c j : PadicAlgCl p) * π ^ (j : ℕ)‖) = 0 := by
              rw [← ih ht, hft, norm_zero]
            rw [h0, max_eq_left (norm_nonneg _)]
          · have hne : ‖(c a : PadicAlgCl p) * π ^ (a : ℕ)‖ ≠
                ‖∑ j ∈ t, (c j : PadicAlgCl p) * π ^ (j : ℕ)‖ := by
              rw [ih ht]
              obtain ⟨b, hbt, hb⟩ := Finset.exists_mem_eq_sup' ht
                (fun j ↦ ‖(c j : PadicAlgCl p) * π ^ (j : ℕ)‖)
              rw [hb]
              intro heq
              have hfb : (c b : PadicAlgCl p) * π ^ (b : ℕ) ≠ 0 := fun h0 ↦ by
                have hsup0 : ‖∑ j ∈ t, (c j : PadicAlgCl p) * π ^ (j : ℕ)‖ = 0 := by
                  rw [ih ht, hb, h0, norm_zero]
                exact hft (norm_eq_zero.mp hsup0)
              have hab := hinj a (Finset.mem_univ _) b (Finset.mem_univ _) hfa hfb heq
              exact hat (hab ▸ hbt)
            rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, ih ht]
  simpa [norm_mul, norm_pow] using hsum_sup Finset.univ ⟨⟨0, hp.out.pos⟩, Finset.mem_univ _⟩

private lemma cycField_step_norm_trace (n : ℕ) (hn : 1 ≤ n) :
    let : Algebra (cycField p n) (cycField p (n + 1)) :=
      (Subfield.inclusion (cycField_mono p (Nat.le_succ n))).toAlgebra
    ∀ x : cycField p (n + 1),
      ‖((p : ℚ_[p])⁻¹ : PadicAlgCl p) *
          (Algebra.trace (cycField p n) (cycField p (n + 1)) x : PadicAlgCl p)‖ ≤
        (p : ℝ) ^ (1 / (p : ℝ) ^ n) * ‖(x : PadicAlgCl p)‖ := by
  intro _ x
  let K := cycField p n
  let L := cycField p (n + 1)
  have : IsScalarTower ℚ_[p] K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional ℚ_[p] K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have _ : FiniteDimensional ℚ_[p] L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have _ : FiniteDimensional K L := FiniteDimensional.right ℚ_[p] K L
  have hfr : Module.finrank K L = p := cycField_step_finrank p n hn
  let ζL : L := ⟨padicAlgClRoot p (n + 1), IntermediateField.mem_adjoin_simple_self ℚ_[p] _⟩
  let πL : L := ζL - 1
  have htr_pi : ∀ j : ℕ, j < p →
      Algebra.trace K L (πL ^ j) = ((-1 : K) ^ j) * (p : K) :=
    cycField_step_trace_pi p n hn
  have hπ_pow : ‖(πL : PadicAlgCl p)‖ ^ (p ^ n * (p - 1)) = (p : ℝ)⁻¹ :=
    norm_padicAlgClRoot_sub_one_pow p n
  have hp_gt1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hπ_pos : 0 < ‖(πL : PadicAlgCl p)‖ := by
    by_contra h0
    have hnorm0 : ‖(πL : PadicAlgCl p)‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
    rw [hnorm0, zero_pow (mul_pos (pow_pos hp.out.pos n) (by have := hp.out.one_lt; omega)).ne']
      at hπ_pow
    exact (inv_pos.mpr (by linarith : (0 : ℝ) < p)).ne hπ_pow
  have hnorm_orth : ∀ c : Fin p → K,
      ‖∑ j : Fin p, (c j : PadicAlgCl p) * (πL : PadicAlgCl p) ^ (j : ℕ)‖ =
        Finset.univ.sup' ⟨⟨0, hp.out.pos⟩, Finset.mem_univ _⟩
          (fun j ↦ ‖(c j : PadicAlgCl p)‖ * ‖(πL : PadicAlgCl p)‖ ^ (j : ℕ)) :=
    cycField_step_norm_orth p n hn
  have hli : LinearIndependent K (fun j : Fin p ↦ πL ^ (j : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc0 : ∑ j : Fin p, (c j : PadicAlgCl p) * (πL : PadicAlgCl p) ^ (j : ℕ) = 0 := by
      have h1 := congrArg L.val hc
      rw [map_zero, map_sum] at h1
      exact (Finset.sum_congr rfl fun j _ ↦ rfl).trans h1
    have hsup := hnorm_orth c
    rw [hc0, norm_zero] at hsup
    have hle : ‖(c i : PadicAlgCl p)‖ * ‖(πL : PadicAlgCl p)‖ ^ (i : ℕ) ≤ 0 :=
      hsup.symm ▸ Finset.le_sup'
        (f := fun j ↦ ‖(c j : PadicAlgCl p)‖ * ‖(πL : PadicAlgCl p)‖ ^ (j : ℕ)) (Finset.mem_univ i)
    have hci0 : ‖(c i : PadicAlgCl p)‖ = 0 := by
      have hpos : 0 < ‖(πL : PadicAlgCl p)‖ ^ (i : ℕ) := pow_pos hπ_pos _
      nlinarith [norm_nonneg (c i : PadicAlgCl p)]
    exact Subtype.ext (norm_eq_zero.mp hci0)
  let bπ : Module.Basis (Fin p) K L :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hfr])
  let c : Fin p → K := bπ.repr x
  have hx_eq : x = ∑ j : Fin p, c j • πL ^ (j : ℕ) := by
    have h1 := (bπ.sum_repr x).symm
    refine h1.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    congr 1
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) j
  have hx_norm : ‖(x : PadicAlgCl p)‖ =
      Finset.univ.sup' ⟨⟨0, hp.out.pos⟩, Finset.mem_univ _⟩
        (fun j ↦ ‖(c j : PadicAlgCl p)‖ * ‖(πL : PadicAlgCl p)‖ ^ (j : ℕ)) := by
    have hval : (x : PadicAlgCl p) =
        ∑ j : Fin p, (c j : PadicAlgCl p) * (πL : PadicAlgCl p) ^ (j : ℕ) := by
      have h1 := congrArg L.val hx_eq; rw [map_sum] at h1
      exact h1.trans (Finset.sum_congr rfl fun _ _ ↦ rfl)
    rw [hval, hnorm_orth c]
  have htr_x : Algebra.trace K L x = (p : K) * ∑ j : Fin p, (-1 : K) ^ (j : ℕ) * c j := by
    conv_lhs => rw [hx_eq]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, htr_pi (j : ℕ) j.2, smul_eq_mul]; ring
  have hval_tr : ((p : ℚ_[p])⁻¹ : PadicAlgCl p) * (Algebra.trace K L x : PadicAlgCl p) =
      ∑ j : Fin p, (-1 : PadicAlgCl p) ^ (j : ℕ) * (c j : PadicAlgCl p) := by
    change (algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]))⁻¹ * K.val (Algebra.trace K L x) = _
    rw [htr_x, map_mul, map_natCast, map_natCast, map_sum, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero), one_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_pow, map_neg, map_one]; rfl
  rw [hval_tr]
  have hπ_le1 : ‖(πL : PadicAlgCl p)‖ ≤ 1 := by
    by_contra hgt
    have hgt1 : 1 < ‖(πL : PadicAlgCl p)‖ := not_le.mp hgt
    have hpow_gt : 1 < ‖(πL : PadicAlgCl p)‖ ^ (p ^ n * (p - 1)) :=
      one_lt_pow₀ hgt1 (mul_pos (pow_pos hp.out.pos n) (by have := hp.out.one_lt; omega)).ne'
    rw [hπ_pow] at hpow_gt
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
    linarith
  have hπ_inv_pow : (‖(πL : PadicAlgCl p)‖ ^ (p - 1))⁻¹ = (p : ℝ) ^ (1 / (p : ℝ) ^ n) := by
    have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by linarith) n
    have h1 : (‖(πL : PadicAlgCl p)‖ ^ (p - 1)) ^ (p ^ n) = (p : ℝ)⁻¹ := by
      rw [← pow_mul, mul_comm, hπ_pow]
    have h2 := congrArg (fun t : ℝ ↦ t ^ (((p ^ n : ℕ) : ℝ)⁻¹)) h1
    rw [Real.pow_rpow_inv_natCast (pow_nonneg (norm_nonneg _) _)
      (pow_ne_zero n hp.out.ne_zero)] at h2
    rw [h2, ← Real.inv_rpow (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ p)), inv_inv, Nat.cast_pow,
      one_div]
  have hterm : ∀ j : Fin p, ‖(-1 : PadicAlgCl p) ^ (j : ℕ) * (c j : PadicAlgCl p)‖ ≤
      (p : ℝ) ^ (1 / (p : ℝ) ^ n) * ‖(x : PadicAlgCl p)‖ := fun j ↦ by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hle_sup :
        ‖(c j : PadicAlgCl p)‖ * ‖(πL : PadicAlgCl p)‖ ^ (j : ℕ) ≤ ‖(x : PadicAlgCl p)‖ := by
      rw [hx_norm]
      exact Finset.le_sup'
        (f := fun j : Fin p ↦ ‖(c j : PadicAlgCl p)‖ * ‖(πL : PadicAlgCl p)‖ ^ (j : ℕ))
        (Finset.mem_univ j)
    have hj_le : (j : ℕ) ≤ p - 1 := Nat.le_sub_one_of_lt j.2
    have hpow_ge : ‖(πL : PadicAlgCl p)‖ ^ (p - 1) ≤ ‖(πL : PadicAlgCl p)‖ ^ (j : ℕ) :=
      pow_le_pow_of_le_one (norm_nonneg _) hπ_le1 hj_le
    have hmul : ‖(c j : PadicAlgCl p)‖ * ‖(πL : PadicAlgCl p)‖ ^ (p - 1) ≤ ‖(x : PadicAlgCl p)‖ :=
      (mul_le_mul_of_nonneg_left hpow_ge (norm_nonneg _)).trans hle_sup
    have hpos : 0 < ‖(πL : PadicAlgCl p)‖ ^ (p - 1) := pow_pos hπ_pos _
    rw [← hπ_inv_pow, mul_comm, ← div_eq_mul_inv]
    exact (le_div_iff₀ hpos).mpr hmul
  have hsum_le : ∀ s : Finset (Fin p),
      ‖∑ j ∈ s, (-1 : PadicAlgCl p) ^ (j : ℕ) * (c j : PadicAlgCl p)‖ ≤
        (p : ℝ) ^ (1 / (p : ℝ) ^ n) * ‖(x : PadicAlgCl p)‖ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, norm_zero]
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _) (norm_nonneg _)
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hterm j) ih)
  exact hsum_le Finset.univ

private lemma cycField_iterated_norm_trace {m N : ℕ} (hm : 1 ≤ m) (hmn : m ≤ N) :
    let : Algebra (cycField p m) (cycField p N) :=
      (Subfield.inclusion (cycField_mono p hmn)).toAlgebra
    ∀ x : cycField p N,
      ‖((p : ℚ_[p]) ^ (N - m))⁻¹ • (Algebra.trace (cycField p m) (cycField p N) x : PadicAlgCl p)‖ ≤
        (p : ℝ) * ‖(x : PadicAlgCl p)‖ := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hbound : ∀ (t : ℕ),
      let : Algebra (cycField p m) (cycField p (m + t)) :=
        (Subfield.inclusion (cycField_mono p (Nat.le_add_right m t))).toAlgebra
      ∀ x : cycField p (m + t),
        ‖((p : ℚ_[p]) ^ t)⁻¹ •
            (Algebra.trace (cycField p m) (cycField p (m + t)) x : PadicAlgCl p)‖ ≤
          (∏ k ∈ Finset.Ico m (m + t), (p : ℝ) ^ (1 / (p : ℝ) ^ k)) * ‖(x : PadicAlgCl p)‖ := by
    intro t
    induction t with
    | zero =>
      intro inst x
      have hinst : inst = Algebra.id (cycField p m) :=
        Algebra.algebra_ext _ _ fun _ ↦ rfl
      rw [show Finset.Ico m (m + 0) = ∅ by simp]
      simp only [pow_zero, inv_one, one_smul, Finset.prod_empty, one_mul]
      change ‖((@Algebra.trace (cycField p m) (cycField p m) _ _ inst x) : PadicAlgCl p)‖ ≤ _
      rw [hinst, @Algebra.trace_self (cycField p m) _]
      exact le_rfl
    | succ t ih =>
      intro _ x
      let K := cycField p m
      let M := cycField p (m + t)
      let L := cycField p (m + (t + 1))
      let : Algebra K M := (Subfield.inclusion (cycField_mono p (Nat.le_add_right m t))).toAlgebra
      let : Algebra M L := (Subfield.inclusion (cycField_mono p (Nat.le_succ (m + t)))).toAlgebra
      have : IsScalarTower ℚ_[p] K M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have : IsScalarTower ℚ_[p] M L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have : IsScalarTower ℚ_[p] K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have : IsScalarTower K M L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have _ : FiniteDimensional ℚ_[p] K :=
        IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
      have _ : FiniteDimensional ℚ_[p] M :=
        IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
      have _ : FiniteDimensional ℚ_[p] L :=
        IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
      have _ : FiniteDimensional K M := FiniteDimensional.right ℚ_[p] K M
      have _ : FiniteDimensional M L := FiniteDimensional.right ℚ_[p] M L
      have _ : FiniteDimensional K L := FiniteDimensional.right ℚ_[p] K L
      have htr_trans : Algebra.trace K L x = Algebra.trace K M (Algebra.trace M L x) :=
        (Algebra.trace_trace (R := K) (S := M) (T := L) x).symm
      have h1 := ih (Algebra.trace M L x)
      have h2 := cycField_step_norm_trace p (m + t) (by omega) x
      have hsplit : Finset.Ico m (m + (t + 1)) = insert (m + t) (Finset.Ico m (m + t)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      change ‖((p : ℚ_[p]) ^ (t + 1))⁻¹ • (Algebra.trace K L x : PadicAlgCl p)‖ ≤ _
      rw [hsplit, Finset.prod_insert (by simp), htr_trans]
      have hrew : ((p : ℚ_[p]) ^ (t + 1))⁻¹ •
            (Algebra.trace K M (Algebra.trace M L x) : PadicAlgCl p) =
          ((p : ℚ_[p])⁻¹ : PadicAlgCl p) *
            (((p : ℚ_[p]) ^ t)⁻¹ • (Algebra.trace K M (Algebra.trace M L x) : PadicAlgCl p)) := by
        simp only [Algebra.smul_def, pow_succ, mul_inv, map_mul, map_inv₀]; ring
      have hscale : ‖((p : ℚ_[p]) ^ (t + 1))⁻¹ •
            (Algebra.trace K M (Algebra.trace M L x) : PadicAlgCl p)‖ =
          ‖((p : ℚ_[p])⁻¹ : PadicAlgCl p)‖ *
            ‖((p : ℚ_[p]) ^ t)⁻¹ • (Algebra.trace K M (Algebra.trace M L x) : PadicAlgCl p)‖ := by
        rw [hrew, norm_mul]
      have hscale2 : ‖((p : ℚ_[p])⁻¹ : PadicAlgCl p) * (Algebra.trace M L x : PadicAlgCl p)‖ =
          ‖((p : ℚ_[p])⁻¹ : PadicAlgCl p)‖ * ‖(Algebra.trace M L x : PadicAlgCl p)‖ := norm_mul _ _
      have hprod_nn : 0 ≤ ∏ k ∈ Finset.Ico m (m + t), (p : ℝ) ^ (1 / (p : ℝ) ^ k) :=
        Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg p) _
      calc ‖((p : ℚ_[p]) ^ (t + 1))⁻¹ • (Algebra.trace K M (Algebra.trace M L x) : PadicAlgCl p)‖
          = ‖((p : ℚ_[p])⁻¹ : PadicAlgCl p)‖ *
              ‖((p : ℚ_[p]) ^ t)⁻¹ •
                (Algebra.trace K M (Algebra.trace M L x) : PadicAlgCl p)‖ := hscale
        _ ≤ ‖((p : ℚ_[p])⁻¹ : PadicAlgCl p)‖ *
              ((∏ k ∈ Finset.Ico m (m + t), (p : ℝ) ^ (1 / (p : ℝ) ^ k)) *
                ‖(Algebra.trace M L x : PadicAlgCl p)‖) :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = (∏ k ∈ Finset.Ico m (m + t), (p : ℝ) ^ (1 / (p : ℝ) ^ k)) *
              ‖((p : ℚ_[p])⁻¹ : PadicAlgCl p) * (Algebra.trace M L x : PadicAlgCl p)‖ := by
            rw [hscale2]; ring
        _ ≤ (∏ k ∈ Finset.Ico m (m + t), (p : ℝ) ^ (1 / (p : ℝ) ^ k)) *
              ((p : ℝ) ^ (1 / (p : ℝ) ^ (m + t)) * ‖(x : PadicAlgCl p)‖) :=
            mul_le_mul_of_nonneg_left h2 hprod_nn
        _ = (p : ℝ) ^ (1 / (p : ℝ) ^ (m + t)) *
              (∏ k ∈ Finset.Ico m (m + t), (p : ℝ) ^ (1 / (p : ℝ) ^ k)) * ‖(x : PadicAlgCl p)‖ := by
            ring
  intro _ x
  have h1 := hbound t x
  rw [Nat.add_sub_cancel_left]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < p := by linarith
  rw [← Real.rpow_sum_of_pos hp_pos]
  conv_rhs => rw [← Real.rpow_one (p : ℝ)]
  refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
  have hsum_le : ∑ k ∈ Finset.Ico m (m + t), (1 / (p : ℝ) ^ k) ≤
      ∑ k ∈ Finset.range (m + t), ((p : ℝ)⁻¹) ^ (k + 1) := by
    have hsub : Finset.Ico m (m + t) ⊆ Finset.Ico 1 (m + t) :=
      Finset.Ico_subset_Ico_left hm
    calc ∑ k ∈ Finset.Ico m (m + t), (1 / (p : ℝ) ^ k)
        ≤ ∑ k ∈ Finset.Ico 1 (m + t), (1 / (p : ℝ) ^ k) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ by positivity
      _ ≤ ∑ k ∈ Finset.range (m + t), ((p : ℝ)⁻¹) ^ (k + 1) := by
          have hbij : ∑ k ∈ Finset.Ico 1 (m + t), (1 / (p : ℝ) ^ k) =
              ∑ k ∈ Finset.range (m + t - 1), ((p : ℝ)⁻¹) ^ (k + 1) := by
            refine Finset.sum_bij (fun k _ ↦ k - 1) (fun k hk ↦ ?_) (fun a ha b hb h ↦ ?_)
              (fun b hb ↦ ⟨b + 1, ?_, by omega⟩) (fun k hk ↦ ?_)
            · simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
            · simp only [Finset.mem_Ico] at ha hb; omega
            · simp only [Finset.mem_Ico, Finset.mem_range] at hb ⊢; omega
            · simp only [Finset.mem_Ico] at hk
              rw [Nat.sub_add_cancel hk.1, one_div, inv_pow]
          rw [hbij]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ 1))
            fun k _ _ ↦ by positivity
  refine hsum_le.trans ?_
  have hfactor : ∑ k ∈ Finset.range (m + t), ((p : ℝ)⁻¹) ^ (k + 1) =
      (p : ℝ)⁻¹ * ∑ k ∈ Finset.range (m + t), ((p : ℝ)⁻¹) ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
  rw [hfactor, geom_sum_eq (ne_of_lt (inv_lt_one_of_one_lt₀ hp1))]
  have h1 : ((p : ℝ)⁻¹ ^ (m + t) - 1) / ((p : ℝ)⁻¹ - 1) =
      (1 - (p : ℝ)⁻¹ ^ (m + t)) / (1 - (p : ℝ)⁻¹) := by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  rw [h1]
  have hden : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / (p : ℝ) := by field_simp
  rw [hden]
  have h2 : (p : ℝ)⁻¹ * ((1 - (p : ℝ)⁻¹ ^ (m + t)) / (((p : ℝ) - 1) / (p : ℝ))) =
      (1 - (p : ℝ)⁻¹ ^ (m + t)) / ((p : ℝ) - 1) := by
    have : (p : ℝ) ≠ 0 := hp_pos.ne'
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  rw [h2]
  have hge1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
    have hp2 : (2 : ℝ) ≤ p := mod_cast hp.out.two_le; linarith
  have hnn : 0 ≤ (p : ℝ)⁻¹ ^ (m + t) := by positivity
  exact (div_le_one (by linarith)).mpr (by linarith)

omit hp in
private lemma one_add_p_sq_pow_mod (k : ℕ) :
    p ^ (k + 2) ∣ (1 + p ^ 2) ^ (p ^ k) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨c, hc⟩
    have hpow_ge : 1 ≤ (1 + p ^ 2) ^ (p ^ k) := Nat.one_le_pow _ _ (by positivity)
    have hEq : (1 + p ^ 2) ^ (p ^ k) = 1 + p ^ (k + 2) * c := by omega
    rw [show (1 + p ^ 2) ^ (p ^ (k + 1)) = ((1 + p ^ 2) ^ (p ^ k)) ^ p by
        rw [pow_succ p k, pow_mul],
      hEq]
    have hbin : (1 + p ^ (k + 2) * c) ^ p =
        1 + ∑ j ∈ Finset.Ico 1 (p + 1), (p.choose j) * (p ^ (k + 2) * c) ^ j := by
      rw [add_comm 1, add_pow]
      have hsplit : Finset.range (p + 1) = insert 0 (Finset.Ico 1 (p + 1)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [pow_zero, one_pow, mul_one, one_mul, Nat.choose_zero_right]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [Nat.cast_id]; ring
    rw [hbin, Nat.add_sub_cancel_left]
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjp : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · rw [Nat.choose_one_right, pow_one]
      refine ⟨c, ?_⟩
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']; ring
    · have hpow_le : k + 1 + 2 ≤ (k + 2) * j := by nlinarith
      have hdvd1 : p ^ (k + 1 + 2) ∣ (p ^ (k + 2)) ^ j := by
        rw [← pow_mul]; exact pow_dvd_pow p hpow_le
      rw [mul_pow]
      exact hdvd1.trans (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

/-- **Tate's vanishing theorem** (Tate 1967): for every nonzero integer $i \in \mathbb{Z}$,
$H^0(G_{\mathbb{Q}_p}, \mathbb{C}_p(i)) = 0$. -/
theorem tate_h0_padicComplex_twist_eq_zero {i : ℤ} (hi : i ≠ 0) (c : ℂ_[p])
    (hc : ∀ g : Field.absoluteGaloisGroup ℚ_[p],
      padicComplexGalRingHom p g c *
        algebraMap ℚ_[p] ℂ_[p] (((localCyclotomicCharacter p ℚ_[p] g : ℤ_[p]) : ℚ_[p]) ^ i) = c) :
    c = 0 := by
  let Kinf : IntermediateField ℚ_[p] (PadicAlgCl p) := ⨆ n : ℕ, cycField p n
  have hc_clos : c ∈ closure ((fun z : Kinf ↦ ((z : PadicAlgCl p) : ℂ_[p])) '' Set.univ) := by
    refine ax_sen_tate_intermediateField p Kinf c fun g hg ↦ ?_
    have hχ : localCyclotomicCharacter p ℚ_[p] g = 1 := by
      apply Units.ext
      rw [← PadicInt.ext_of_toZModPow]
      intro n
      rcases eq_or_ne n 0 with rfl | hn0
      · have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
        exact Subsingleton.elim _ _
      · have hfix := hg ⟨padicAlgClRoot p n, le_iSup (cycField p) n
          (IntermediateField.mem_adjoin_simple_self ℚ_[p] _)⟩
        have hgal := padicAlgClRoot_gal_eq p g n
        rw [hfix] at hgal
        have hpow1 : padicAlgClRoot p n ^
            (PadicInt.toZModPow n (localCyclotomicCharacter p ℚ_[p] g : ℤ_[p])).val =
            padicAlgClRoot p n ^ 1 := by simpa using hgal.symm
        have hgt1 : 1 < p ^ n := one_lt_pow₀ hp.out.one_lt hn0
        have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
        have hv : (PadicInt.toZModPow n (localCyclotomicCharacter p ℚ_[p] g : ℤ_[p])).val = 1 :=
          (isPrimitiveRoot_padicAlgClRoot p n).pow_inj (ZMod.val_lt _) hgt1 hpow1
        have hcast : ((PadicInt.toZModPow n (localCyclotomicCharacter p ℚ_[p] g : ℤ_[p])).val :
            ZMod (p ^ n)) = (1 : ZMod (p ^ n)) := by rw [hv, Nat.cast_one]
        simpa [ZMod.natCast_zmod_val] using hcast
    have h1 := hc g
    simpa [hχ] using h1
  have hu_unit : IsUnit ((1 + (p : ℤ_[p]) ^ 2) : ℤ_[p]) := by
    refine PadicInt.isUnit_iff.mpr ?_
    have hp_lt : ‖(p : ℤ_[p]) ^ 2‖ < 1 := by
      rw [norm_pow, PadicInt.norm_p]
      have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
      exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp1) two_ne_zero
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using hp_lt.ne')]
    simpa using hp_lt.le
  obtain ⟨γ, hγ⟩ := TauCeti.surjective_localCyclotomicCharacter_ratPadic p hu_unit.unit
  have hγ_val : (localCyclotomicCharacter p ℚ_[p] γ : ℤ_[p]) = 1 + (p : ℤ_[p]) ^ 2 := by
    rw [hγ]; rfl
  have hnorm_zero : ‖c‖ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg c)
    rw [zero_add]
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
    have happrox1 : ∃ (m : ℕ) (x0 : cycField p m), 2 ≤ m ∧
        ‖c - ((x0 : PadicAlgCl p) : ℂ_[p])‖ < ε / (2 * p) := by
      rw [Metric.mem_closure_iff] at hc_clos
      obtain ⟨y, ⟨⟨z, hz⟩, _, rfl⟩, hy⟩ := hc_clos (ε / (2 * p)) (by positivity)
      have hdir : Directed (· ≤ ·) (cycField p) := fun a b ↦
        ⟨max a b, cycField_mono p (le_max_left a b), cycField_mono p (le_max_right a b)⟩
      rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hdir, Set.mem_iUnion] at hz
      obtain ⟨n, hn⟩ := hz
      let m : ℕ := max n 2
      refine ⟨m, ⟨z, cycField_mono p (le_max_left n 2) hn⟩, le_max_right n 2, ?_⟩
      rw [← dist_eq_norm]; exact hy
    obtain ⟨m, x0, hm2, hx0⟩ := happrox1
    let h : Field.absoluteGaloisGroup ℚ_[p] := γ ^ (p ^ (m - 2))
    have hh_fix : ∀ z : cycField p m, h.toRingEquiv (z : PadicAlgCl p) = z := by
      have hroot_fix : h.toRingEquiv (padicAlgClRoot p m) = padicAlgClRoot p m := by
        rw [padicAlgClRoot_gal_eq]
        have hχh : (localCyclotomicCharacter p ℚ_[p] h : ℤ_[p]) =
            ((1 + p ^ 2) ^ (p ^ (m - 2)) : ℕ) := by
          simp only [h, map_pow, Units.val_pow_eq_pow_val, hγ_val]; push_cast; rfl
        rw [hχh, map_natCast]
        have hdvd : p ^ m ∣ (1 + p ^ 2) ^ (p ^ (m - 2)) - 1 := by
          have := one_add_p_sq_pow_mod p (m - 2)
          rwa [Nat.sub_add_cancel hm2] at this
        have hmod : (((1 + p ^ 2) ^ (p ^ (m - 2)) : ℕ) : ZMod (p ^ m)) = 1 := by
          have hge : 1 ≤ (1 + p ^ 2) ^ (p ^ (m - 2)) := Nat.one_le_pow _ _ (by positivity)
          have hsub0 : (((1 + p ^ 2) ^ (p ^ (m - 2)) : ℕ) : ZMod (p ^ m)) -
              ((1 : ℕ) : ZMod (p ^ m)) = 0 := by
            rw [← Nat.cast_sub hge, ZMod.natCast_eq_zero_iff]
            exact hdvd
          simpa using sub_eq_zero.mp hsub0
        rw [hmod]
        have : Fact (1 < p ^ m) := ⟨one_lt_pow₀ hp.out.one_lt (by omega)⟩
        rw [ZMod.val_one, pow_one]
      intro ⟨z, hz⟩
      refine IntermediateField.adjoin_induction ℚ_[p]
        (motive := fun u _ ↦ h.toRingEquiv u = u)
        (fun u hu ↦ by rw [Set.mem_singleton_iff.mp hu]; exact hroot_fix)
        (fun q ↦ (h : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])).commutes q)
        (fun u v _ _ hu hv ↦ by rw [map_add, hu, hv])
        (fun u _ hu ↦ by rw [map_inv₀, hu])
        (fun u v _ _ hu hv ↦ by rw [map_mul, hu, hv]) hz
    let lam : ℚ_[p] := (((localCyclotomicCharacter p ℚ_[p] h : ℤ_[p]) : ℚ_[p]) ^ (-i))
    have hlam_norm : ‖lam‖ = 1 := by
      dsimp only [lam]
      rw [norm_zpow, ← PadicInt.norm_def,
        PadicInt.isUnit_iff.mp (localCyclotomicCharacter p ℚ_[p] h).isUnit, one_zpow]
    have hlam_ne : lam ≠ 1 := by
      intro h1
      have hχh : (((localCyclotomicCharacter p ℚ_[p] h : ℤ_[p]) : ℚ_[p])) =
          (((1 + p ^ 2) ^ (p ^ (m - 2)) : ℕ) : ℚ_[p]) := by
        simp only [h, map_pow, Units.val_pow_eq_pow_val, hγ_val]; push_cast; rfl
      have hpow_eq : (((1 + p ^ 2) ^ (p ^ (m - 2)) : ℕ) : ℚ_[p]) ^ i.natAbs = 1 := by
        have h2 : (((localCyclotomicCharacter p ℚ_[p] h : ℤ_[p]) : ℚ_[p]) ^ i) = 1 := by
          have : lam⁻¹ = 1 := by rw [h1, inv_one]
          simpa [lam, zpow_neg] using this
        rw [hχh] at h2
        rcases Int.natAbs_eq i with hi_pos | hi_neg
        · rwa [hi_pos, zpow_natCast] at h2
        · have : ((((1 + p ^ 2) ^ (p ^ (m - 2)) : ℕ) : ℚ_[p]) ^ (i.natAbs : ℤ))⁻¹ = 1 := by
            rwa [hi_neg, zpow_neg] at h2
          rw [zpow_natCast] at this; exact inv_eq_one.mp this
      have hpow_nat : ((((1 + p ^ 2) ^ (p ^ (m - 2))) ^ i.natAbs : ℕ) : ℚ_[p]) = (1 : ℕ) := by
        simpa [Nat.cast_pow] using hpow_eq
      rw [Nat.cast_inj] at hpow_nat
      have hgt : 1 < ((1 + p ^ 2) ^ (p ^ (m - 2))) ^ i.natAbs :=
        one_lt_pow₀ (one_lt_pow₀ (by nlinarith [hp.out.pos]) (pow_ne_zero _ hp.out.ne_zero))
          (Int.natAbs_ne_zero.mpr hi)
      omega
    have hlam_sub_pos : 0 < ‖(1 : ℚ_[p]) - lam‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hlam_ne.symm)
    let η : ℝ := min (ε / (2 * p)) (‖(1 : ℚ_[p]) - lam‖ * ε / (2 * p))
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    have happrox2 : ∃ (N : ℕ) (a : cycField p N), m ≤ N ∧
        ‖c - ((a : PadicAlgCl p) : ℂ_[p])‖ < η := by
      rw [Metric.mem_closure_iff] at hc_clos
      obtain ⟨y, ⟨⟨z, hz⟩, _, rfl⟩, hy⟩ := hc_clos η hη_pos
      have hdir : Directed (· ≤ ·) (cycField p) := fun a b ↦
        ⟨max a b, cycField_mono p (le_max_left a b), cycField_mono p (le_max_right a b)⟩
      rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hdir, Set.mem_iUnion] at hz
      obtain ⟨n, hn⟩ := hz
      let N : ℕ := max n m
      refine ⟨N, ⟨z, cycField_mono p (le_max_left n m) hn⟩, le_max_right n m, ?_⟩
      rw [← dist_eq_norm]; exact hy
    obtain ⟨N, a, hmN, ha⟩ := happrox2
    let : Algebra (cycField p m) (cycField p N) :=
      (Subfield.inclusion (cycField_mono p hmN)).toAlgebra
    have : IsScalarTower ℚ_[p] (cycField p m) (cycField p N) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let R : cycField p N →ₗ[ℚ_[p]] PadicAlgCl p :=
      (((p : ℚ_[p]) ^ (N - m))⁻¹ • (cycField p m).val.toLinearMap).comp
        ((Algebra.trace (cycField p m) (cycField p N)).restrictScalars ℚ_[p])
    have hR_bound : ∀ u : cycField p N, ‖R u‖ ≤ (p : ℝ) * ‖(u : PadicAlgCl p)‖ := fun u ↦ by
      simpa [R] using cycField_iterated_norm_trace p (by omega : 1 ≤ m) hmN u
    have hR_fix_x0 : R (algebraMap (cycField p m) (cycField p N) x0) = (x0 : PadicAlgCl p) := by
      have _ : FiniteDimensional ℚ_[p] (cycField p m) :=
        IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
      have _ : FiniteDimensional ℚ_[p] (cycField p N) :=
        IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
      have _ : FiniteDimensional (cycField p m) (cycField p N) :=
        FiniteDimensional.right ℚ_[p] (cycField p m) (cycField p N)
      have hfrN : Module.finrank (cycField p m) (cycField p N) = p ^ (N - m) := by
        have hmul := Module.finrank_mul_finrank ℚ_[p] (cycField p m) (cycField p N)
        rw [cycField_finrank p m, cycField_finrank p N,
          Nat.totient_prime_pow hp.out (by omega : 0 < m),
          Nat.totient_prime_pow hp.out (by omega : 0 < N)] at hmul
        have hpow : p ^ (N - 1) * (p - 1) = (p ^ (m - 1) * (p - 1)) * p ^ (N - m) := by
          have : p ^ (N - 1) = p ^ (m - 1) * p ^ (N - m) := by
            rw [← pow_add]; congr 1; omega
          rw [this]; ring
        have hpos : 0 < p ^ (m - 1) * (p - 1) :=
          mul_pos (pow_pos hp.out.pos _) (by have := hp.out.one_lt; omega)
        exact Nat.eq_of_mul_eq_mul_left hpos (by linarith)
      simp only [R, LinearMap.comp_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
        IntermediateField.coe_val, Algebra.smul_def]
      change algebraMap ℚ_[p] (PadicAlgCl p) ((p : ℚ_[p]) ^ (N - m))⁻¹ *
        (cycField p m).val (Algebra.trace (cycField p m) (cycField p N)
          (algebraMap (cycField p m) (cycField p N) x0)) = _
      rw [Algebra.trace_algebraMap, hfrN, nsmul_eq_mul, map_mul, map_natCast, Nat.cast_pow,
        ← mul_assoc]
      have h1 : algebraMap ℚ_[p] (PadicAlgCl p) ((p : ℚ_[p]) ^ (N - m))⁻¹ *
          (p : PadicAlgCl p) ^ (N - m) = 1 := by
        have hp_c : (p : PadicAlgCl p) ^ (N - m) =
            algebraMap ℚ_[p] (PadicAlgCl p) ((p : ℚ_[p]) ^ (N - m)) := by simp
        rw [hp_c, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)),
          map_one]
      rw [h1, one_mul]; rfl
    have hh_pres_N : ∀ u : cycField p N, h.toRingEquiv (u : PadicAlgCl p) ∈ cycField p N := by
      intro ⟨u, hu⟩
      refine IntermediateField.adjoin_induction ℚ_[p]
        (motive := fun v _ ↦ h.toRingEquiv v ∈ cycField p N)
        (fun v hv ↦ by
          rw [Set.mem_singleton_iff.mp hv, padicAlgClRoot_gal_eq]
          exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ_[p] _) _)
        (fun q ↦ by
          have hq : h.toRingEquiv (algebraMap ℚ_[p] (PadicAlgCl p) q) =
              algebraMap ℚ_[p] (PadicAlgCl p) q :=
            (h : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])).commutes q
          rw [hq]; exact IntermediateField.algebraMap_mem _ q)
        (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
        (fun u _ hu ↦ by rw [map_inv₀]; exact inv_mem hu)
        (fun u v _ _ hu hv ↦ by rw [map_mul]; exact mul_mem hu hv) hu
    let ehHom : cycField p N →ₐ[cycField p m] cycField p N :=
      { toFun := fun u ↦ ⟨h.toRingEquiv (u : PadicAlgCl p), hh_pres_N u⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun u v ↦ Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun u v ↦ Subtype.ext (map_add _ _ _)
        commutes' := fun z ↦ Subtype.ext (hh_fix z) }
    have heh_inj : Function.Injective ehHom :=
      fun u v huv ↦ Subtype.ext (h.toRingEquiv.injective (congrArg Subtype.val huv))
    let eh : cycField p N ≃ₐ[cycField p m] cycField p N :=
      AlgEquiv.ofBijective ehHom ⟨heh_inj, by
        have _ : FiniteDimensional ℚ_[p] (cycField p N) :=
          IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
        have _ : FiniteDimensional (cycField p m) (cycField p N) :=
          FiniteDimensional.right ℚ_[p] (cycField p m) (cycField p N)
        exact LinearMap.surjective_of_injective (f := ehHom.toLinearMap) heh_inj⟩
    have hR_eh : R (eh a) = R a := by
      have htr_eq : Algebra.trace (cycField p m) (cycField p N) (eh a) =
          Algebra.trace (cycField p m) (cycField p N) a := by
        rw [Algebra.trace_apply, Algebra.trace_apply,
          ← LinearMap.trace_conj' (Algebra.lmul (cycField p m) (cycField p N) a) eh.toLinearEquiv]
        congr 1; ext u; simp [eh]
      change ((p : ℚ_[p]) ^ (N - m))⁻¹ •
          ((Algebra.trace (cycField p m) (cycField p N) (eh a) : cycField p m) : PadicAlgCl p) = _
      rw [htr_eq]; rfl
    have hhc : padicComplexGalRingHom p h c = algebraMap ℚ_[p] ℂ_[p] lam * c := by
      have h1 := hc h
      have hmul := congrArg (· * algebraMap ℚ_[p] ℂ_[p] lam) h1
      rw [mul_assoc, ← map_mul] at hmul
      have hcan : (((localCyclotomicCharacter p ℚ_[p] h : ℤ_[p]) : ℚ_[p]) ^ i) * lam = 1 := by
        dsimp only [lam]; rw [zpow_neg, mul_inv_cancel₀
          (zpow_ne_zero i (PadicInt.coe_ne_zero.mpr (localCyclotomicCharacter p ℚ_[p] h).ne_zero))]
      rw [hcan, map_one, mul_one, mul_comm] at hmul
      exact hmul
    have hdiff_ha : ‖((eh a - lam • a : cycField p N) : PadicAlgCl p)‖ < η := by
      rw [← PadicComplex.norm_extends]
      have hcoe : (((eh a - lam • a : cycField p N) : PadicAlgCl p) : ℂ_[p]) =
          padicComplexGalRingHom p h (((a : PadicAlgCl p) : ℂ_[p]) - c) +
            algebraMap ℚ_[p] ℂ_[p] lam * (c - ((a : PadicAlgCl p) : ℂ_[p])) := by
        have hsub : ((eh a - lam • a : cycField p N) : PadicAlgCl p) =
            h.toRingEquiv (a : PadicAlgCl p) -
              algebraMap ℚ_[p] (PadicAlgCl p) lam * (a : PadicAlgCl p) := by
          change (cycField p N).val (eh a - lam • a) = _
          rw [map_sub, Algebra.smul_def, map_mul, AlgHom.commutes]; rfl
        rw [hsub, PadicComplex.coe_eq, map_sub, map_mul,
          ← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p],
          ← PadicComplex.coe_eq, ← PadicComplex.coe_eq, map_sub, padicComplexGalRingHom_coe, hhc]
        ring
      rw [hcoe]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · rw [norm_padicComplexGalRingHom, norm_sub_rev]; exact ha
      · rw [norm_mul, norm_algebraMap', hlam_norm, one_mul]; exact ha
    have hRa_bound : ‖R a‖ < ε / 2 := by
      have hlin : R (eh a - lam • a) = (1 - lam) • R a := by
        rw [map_sub, map_smul, hR_eh, sub_smul, one_smul]
      have h1 : ‖(1 - lam) • R a‖ < (p : ℝ) * η := by
        rw [← hlin]
        exact (hR_bound _).trans_lt (mul_lt_mul_of_pos_left hdiff_ha hp_pos)
      have hsm : ‖(1 - lam) • R a‖ = ‖(1 : ℚ_[p]) - lam‖ * ‖R a‖ := by
        rw [Algebra.smul_def, norm_mul, ← PadicComplex.norm_extends, PadicComplex.coe_eq,
          ← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p], norm_algebraMap']
      rw [hsm] at h1
      have hη2 : (p : ℝ) * η ≤ ‖(1 : ℚ_[p]) - lam‖ * (ε / 2) := by
        calc (p : ℝ) * η ≤ (p : ℝ) * (‖(1 : ℚ_[p]) - lam‖ * ε / (2 * p)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hp_pos.le
          _ = ‖(1 : ℚ_[p]) - lam‖ * (ε / 2) := by field_simp
      exact lt_of_mul_lt_mul_left (h1.trans_le hη2) hlam_sub_pos.le
    have hx0_Ra : ‖(x0 : PadicAlgCl p) - R a‖ < ε / 2 := by
      have h1 : (x0 : PadicAlgCl p) - R a =
          R (algebraMap (cycField p m) (cycField p N) x0 - a) := by
        rw [map_sub, hR_fix_x0]
      rw [h1]
      have hx0a : ‖((algebraMap (cycField p m) (cycField p N) x0 - a : cycField p N) :
          PadicAlgCl p)‖ < ε / (2 * p) := by
        rw [← PadicComplex.norm_extends]
        have hcoe : (((algebraMap (cycField p m) (cycField p N) x0 - a : cycField p N) :
            PadicAlgCl p) : ℂ_[p]) =
            (((x0 : PadicAlgCl p) : ℂ_[p]) - c) + (c - ((a : PadicAlgCl p) : ℂ_[p])) := by
          have hsub : ((algebraMap (cycField p m) (cycField p N) x0 - a : cycField p N) :
              PadicAlgCl p) = (x0 : PadicAlgCl p) - (a : PadicAlgCl p) := by
            change (cycField p N).val (algebraMap (cycField p m) (cycField p N) x0 - a) = _
            rw [map_sub]; rfl
          rw [hsub, PadicComplex.coe_eq, map_sub, ← PadicComplex.coe_eq, ← PadicComplex.coe_eq]
          ring
        rw [hcoe]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
        · rw [norm_sub_rev]; exact hx0
        · exact ha.trans_le (min_le_left _ _)
      calc ‖R (algebraMap (cycField p m) (cycField p N) x0 - a)‖
          ≤ (p : ℝ) * ‖((algebraMap (cycField p m) (cycField p N) x0 - a : cycField p N) :
              PadicAlgCl p)‖ := hR_bound _
        _ < (p : ℝ) * (ε / (2 * p)) := mul_lt_mul_of_pos_left hx0a hp_pos
        _ = ε / 2 := by field_simp
    have hc_le : ‖c‖ < ε / 2 := by
      have hdecomp : c = (c - ((x0 : PadicAlgCl p) : ℂ_[p])) +
          ((((x0 : PadicAlgCl p) - R a : PadicAlgCl p) : ℂ_[p]) +
            ((R a : PadicAlgCl p) : ℂ_[p])) := by
        rw [PadicComplex.coe_eq p ((x0 : PadicAlgCl p) - R a), map_sub,
          ← PadicComplex.coe_eq, ← PadicComplex.coe_eq]
        ring
      rw [hdecomp]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt ?_ ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)))
      · have hp1 : (1 : ℝ) ≤ p := mod_cast hp.out.pos
        exact hx0.trans_le (div_le_div_of_nonneg_left hε.le zero_lt_two (by linarith))
      · rwa [PadicComplex.norm_extends]
      · rwa [PadicComplex.norm_extends]
    linarith
  exact norm_eq_zero.mp hnorm_zero

end TateVanishing

end PaperLib.NumberTheory.EulerSystems.Kato.BcrisDeRhamEmbedding
