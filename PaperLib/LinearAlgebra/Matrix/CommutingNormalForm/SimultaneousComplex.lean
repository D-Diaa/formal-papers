module

public import PaperLib.LinearAlgebra.Matrix.CommutingNormalForm.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import PaperLib.LinearAlgebra.Eigenspace.Fitting
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Simultaneous Primary Splitting, Nilpotent Triangularization, and Complex Normal Form

This module establishes the primary polynomial kernel splitting, simultaneous strictly
lower-triangularization of commuting nilpotent endomorphisms, and the simultaneous
block-triangular normal form theorem for pairwise commuting families and commutative submonoids of
square matrices over an algebraically closed field `K` (in particular `K = ℂ`). All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.Matrix.isCompl_ker_aeval_of_isCoprime_of_commute`: coprime polynomial kernel
  splitting `V = ker p₁(f₀) ⊕ ker p₂(f₀)` into nontrivial subspaces invariant under a commuting
  family.
* `PaperLib.Matrix.exists_ne_zero_forall_apply_eq_zero_of_commute_of_isNilpotent`: existence of a
  nonzero common null vector for a pairwise commuting family of nilpotent endomorphisms on a
  nonzero finite-dimensional vector space.
* `PaperLib.Matrix.exists_basis_strictlyLowerTriangular_of_commute_of_isNilpotent`: simultaneous
  strictly lower-triangular basis for any pairwise commuting family of nilpotent endomorphisms.
* `PaperLib.Matrix.toMatrix_compl_basis_eq_fromBlocks`: block-diagonal matrix representation of
  an endomorphism preserving a complementary pair of subspaces.
* `PaperLib.Matrix.exists_basis_ayadiMarzouguiComplexSubring`,
  `PaperLib.Matrix.simultaneous_ayadiMarzouguiComplexSubring`,
  `PaperLib.Matrix.simultaneous_ayadiMarzouguiComplexSubring_submonoid`: simultaneous conjugation of
  any commuting family or commutative submonoid over an algebraically closed field into
  `PaperLib.Matrix.ayadiMarzouguiComplexSubring K η`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  ISBN 978-0-521-54823-6, DOI `10.1017/cbo9781139020411`.
* F. R. Gantmacher, *The Theory of Matrices*, Chelsea Publishing Company, 1959 (repr. 1984).
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer, 1972,
  DOI `10.1007/978-1-4612-6398-2`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix
open Polynomial

/-! ### 1. Primary kernel splitting and commuting nilpotent triangularization -/

section PrimaryAndNilpotent

/-- If `p₁, p₂ : K[X]` are coprime polynomials such that `(p₁ * p₂)(f₀) = 0` while `p₁(f₀) ≠ 0`
and `p₂(f₀) ≠ 0`, then `V = ker p₁(f₀) ⊕ ker p₂(f₀)` is a direct sum of two nonzero proper
subspaces, each invariant under every endomorphism commuting with `f₀`. -/
theorem isCompl_ker_aeval_of_isCoprime_of_commute {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V]
    (F : Set (Module.End K V)) (hcomm : ∀ f ∈ F, ∀ g ∈ F, Commute f g)
    {f₀ : Module.End K V} (hf₀ : f₀ ∈ F) {p₁ p₂ : K[X]} (hp : IsCoprime p₁ p₂)
    (hkill : aeval f₀ (p₁ * p₂) = 0) (hp₁ : aeval f₀ p₁ ≠ 0) (hp₂ : aeval f₀ p₂ ≠ 0) :
    IsCompl (LinearMap.ker (aeval f₀ p₁)) (LinearMap.ker (aeval f₀ p₂)) ∧
      LinearMap.ker (aeval f₀ p₁) ≠ ⊥ ∧ LinearMap.ker (aeval f₀ p₁) ≠ ⊤ ∧
      LinearMap.ker (aeval f₀ p₂) ≠ ⊥ ∧ LinearMap.ker (aeval f₀ p₂) ≠ ⊤ ∧
      (∀ f ∈ F, ∀ x ∈ LinearMap.ker (aeval f₀ p₁), f x ∈ LinearMap.ker (aeval f₀ p₁)) ∧
      (∀ f ∈ F, ∀ x ∈ LinearMap.ker (aeval f₀ p₂), f x ∈ LinearMap.ker (aeval f₀ p₂)) := by
  have hcompl := Module.End.isCompl_ker_aeval_of_isCoprime_of_aeval_mul_eq_zero hp hkill
  have hne_top {q : K[X]} (hq : aeval f₀ q ≠ 0) : LinearMap.ker (aeval f₀ q) ≠ ⊤ := fun htop ↦
    hq (LinearMap.ker_eq_top.mp htop)
  have hne_bot₁ : LinearMap.ker (aeval f₀ p₁) ≠ ⊥ := fun hbot ↦ by
    have htop₂ : LinearMap.ker (aeval f₀ p₂) = ⊤ := by
      simpa [hbot] using hcompl.codisjoint
    exact hne_top hp₂ htop₂
  have hne_bot₂ : LinearMap.ker (aeval f₀ p₂) ≠ ⊥ := fun hbot ↦ by
    have htop₁ : LinearMap.ker (aeval f₀ p₁) = ⊤ := by
      simpa [hbot] using hcompl.codisjoint
    exact hne_top hp₁ htop₁
  have hinv (q : K[X]) (f : Module.End K V) (hf : f ∈ F) (x : V)
      (hx : x ∈ LinearMap.ker (aeval f₀ q)) : f x ∈ LinearMap.ker (aeval f₀ q) := by
    rw [LinearMap.mem_ker] at hx ⊢
    have hc : Commute (aeval f₀ q) f := Module.End.commute_aeval_left (hcomm f₀ hf₀ f hf) q
    calc
      aeval f₀ q (f x) = (aeval f₀ q * f) x := rfl
      _ = (f * aeval f₀ q) x := by rw [hc.eq]
      _ = f (aeval f₀ q x) := rfl
      _ = 0 := by rw [hx, map_zero]
  exact ⟨hcompl, hne_bot₁, hne_top hp₁, hne_bot₂, hne_top hp₂, hinv p₁, hinv p₂⟩

private lemma exists_ne_zero_apply_eq_zero_of_isNilpotent {K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] [Nontrivial W] {h : Module.End K W} (hh : IsNilpotent h) :
    ∃ w : W, w ≠ 0 ∧ h w = 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : W)
  obtain ⟨m, hm⟩ := hh
  have hm_x : (h ^ m) x = 0 := by simp [hm]
  clear hm
  revert hm_x
  induction m with
  | zero =>
    intro hm_x
    rw [pow_zero] at hm_x
    exact absurd hm_x hx
  | succ k ih =>
    intro hm_x
    by_cases hk : (h ^ k) x = 0
    · exact ih hk
    · refine ⟨(h ^ k) x, hk, ?_⟩
      simpa [pow_succ'] using hm_x

/-- Every pairwise commuting family of nilpotent endomorphisms on a nonzero finite-dimensional
vector space possesses a nonzero common null vector. -/
theorem exists_ne_zero_forall_apply_eq_zero_of_commute_of_isNilpotent {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hdim : 0 < Module.finrank K V)
    (F : Set (Module.End K V)) (hcomm : ∀ f ∈ F, ∀ g ∈ F, Commute f g)
    (hnil : ∀ f ∈ F, IsNilpotent f) :
    ∃ v : V, v ≠ 0 ∧ ∀ f ∈ F, f v = 0 := by
  classical
  let S : Submodule K (Module.End K V) := Submodule.span K F
  have hS_comm : ∀ a ∈ S, ∀ b ∈ S, Commute a b := by
    intro a ha
    refine Submodule.span_induction (fun f hf b hb ↦ ?_) (fun b _ ↦ Commute.zero_left b)
      (fun x y _ _ hx hy b hb ↦ (hx b hb).add_left (hy b hb))
      (fun c x _ hx b hb ↦ (hx b hb).smul_left c) ha
    refine Submodule.span_induction (fun g hg ↦ hcomm f hf g hg) (Commute.zero_right f)
      (fun x y _ _ hx hy ↦ hx.add_right hy) (fun c x _ hx ↦ hx.smul_right c) hb
  have hS_nil : ∀ a ∈ S, IsNilpotent a := by
    intro a ha
    refine Submodule.span_induction (fun f hf ↦ hnil f hf) IsNilpotent.zero
      (fun x y hx hy ihx ihy ↦ (hS_comm x hx y hy).isNilpotent_add ihx ihy)
      (fun c x _ ihx ↦ ihx.smul c) ha
  let d : ℕ := Module.finrank K S
  let b : Module.Basis (Fin d) K S := Module.finBasis K S
  have hstep : ∀ k ≤ d, ∃ W : Submodule K V, W ≠ ⊥ ∧
      (∀ g ∈ S, ∀ x ∈ W, g x ∈ W) ∧
      ∀ (i : Fin d), i.1 < k → ∀ x ∈ W, (b i : Module.End K V) x = 0 := by
    intro k hk
    induction k with
    | zero =>
      have : Nontrivial V := Module.finrank_pos_iff.mp hdim
      exact ⟨⊤, top_ne_bot, fun _ _ _ _ ↦ trivial, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨W, hW_ne, hW_inv, hW_ker⟩ := ih (Nat.le_of_succ_le hk)
      let i₀ : Fin d := ⟨k, hk⟩
      let h : Module.End K V := (b i₀ : Module.End K V)
      have hh_mem : h ∈ S := (b i₀).2
      have hh_nil : IsNilpotent h := hS_nil h hh_mem
      have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW_ne
      let hW_map : Module.End K W := h.restrict (hW_inv h hh_mem)
      have hhW_nil : IsNilpotent hW_map := by
        obtain ⟨m, hm⟩ := hh_nil
        refine ⟨m, LinearMap.ext fun x ↦ Subtype.ext ?_⟩
        have hpow : ∀ r : ℕ, ((hW_map ^ r) x : V) = (h ^ r) x.1 := by
          intro r
          induction r with
          | zero => rfl
          | succ r ihr =>
            rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
            change h ((hW_map ^ r) x : V) = h ((h ^ r) x.1)
            rw [ihr]
        rw [hpow, hm, LinearMap.zero_apply]
        rfl
      obtain ⟨w, hw0, hhw⟩ := exists_ne_zero_apply_eq_zero_of_isNilpotent hhW_nil
      have hhw' : h w.1 = 0 := congrArg Subtype.val hhw
      refine ⟨W ⊓ LinearMap.ker h, fun hbot ↦ hw0 ?_, fun g hg x hx ↦ ?_, fun i hi x hx ↦ ?_⟩
      · have hmem : w.1 ∈ W ⊓ LinearMap.ker h := ⟨w.2, LinearMap.mem_ker.mpr hhw'⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact Subtype.ext hmem
      · refine ⟨hW_inv g hg x hx.1, LinearMap.mem_ker.mpr ?_⟩
        have hc := hS_comm h hh_mem g hg
        calc
          h (g x) = (h * g) x := rfl
          _ = (g * h) x := by rw [hc.eq]
          _ = g (h x) := rfl
          _ = 0 := by rw [LinearMap.mem_ker.mp hx.2, map_zero]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hieq
        · exact hW_ker i hilt x hx.1
        · have hi_eq : i = i₀ := Fin.ext hieq
          rw [hi_eq]
          exact LinearMap.mem_ker.mp hx.2
  obtain ⟨Wd, hWd_ne, _, hWd_ker⟩ := hstep d le_rfl
  obtain ⟨v, hv_mem, hv0⟩ := Wd.ne_bot_iff.mp hWd_ne
  refine ⟨v, hv0, fun f hf ↦ ?_⟩
  have hfS : f ∈ S := Submodule.subset_span hf
  have hf_eq : (⟨f, hfS⟩ : S) = ∑ i : Fin d, b.repr ⟨f, hfS⟩ i • b i := (b.sum_repr _).symm
  have hf_val : f = ∑ i : Fin d, b.repr ⟨f, hfS⟩ i • (b i : Module.End K V) := by
    have h1 := congrArg Subtype.val hf_eq
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using h1
  rw [hf_val, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [LinearMap.smul_apply, hWd_ker i i.isLt v hv_mem, smul_zero]

/-- Any pairwise commuting family of nilpotent endomorphisms on a finite-dimensional `K`-vector
space admits a `K`-basis in which every endomorphism in the family has a strictly lower-triangular
matrix (`i ≤ j → toMatrix b b f i j = 0`). -/
theorem exists_basis_strictlyLowerTriangular_of_commute_of_isNilpotent {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (F : Set (Module.End K V)) (hcomm : ∀ f ∈ F, ∀ g ∈ F, Commute f g)
    (hnil : ∀ f ∈ F, IsNilpotent f) :
    ∃ b : Module.Basis (Fin (Module.finrank K V)) K V,
      ∀ f ∈ F, ∀ i j : Fin (Module.finrank K V), i ≤ j → LinearMap.toMatrix b b f i j = 0 := by
  classical
  suffices h : ∀ (m : ℕ) (W : Type _) [AddCommGroup W] [Module K W] [FiniteDimensional K W],
      Module.finrank K W = m →
      ∀ (G : Set (Module.End K W)), (∀ f ∈ G, ∀ g ∈ G, Commute f g) →
      (∀ f ∈ G, IsNilpotent f) →
      ∃ b : Module.Basis (Fin m) K W,
        ∀ f ∈ G, ∀ i j : Fin m, i ≤ j → LinearMap.toMatrix b b f i j = 0 by
    exact h (Module.finrank K V) V rfl F hcomm hnil
  intro m
  induction m with
  | zero =>
    intro W _ _ _ hm G _ _
    have : Subsingleton W := Module.finrank_zero_iff.mp hm
    refine ⟨Module.Basis.empty W, fun _ _ i _ _ ↦ Fin.elim0 i⟩
  | succ k ih =>
    intro W _ _ _ hm G hG_comm hG_nil
    obtain ⟨v_last, hv_ne, hv_ker⟩ := exists_ne_zero_forall_apply_eq_zero_of_commute_of_isNilpotent
      (hm ▸ Nat.succ_pos k) G hG_comm hG_nil
    let L : Submodule K W := Submodule.span K ({v_last} : Set W)
    have hL_dim : Module.finrank K L = 1 := finrank_span_singleton hv_ne
    have hQ_dim : Module.finrank K (W ⧸ L) = k := by
      have hsum := Submodule.finrank_quotient_add_finrank L
      omega
    have hL_inv : ∀ f ∈ G, ∀ x ∈ L, f x ∈ L := by
      intro f hf x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul, hv_ker f hf, smul_zero]
      exact Submodule.zero_mem L
    let mapQ_of : ∀ f ∈ G, Module.End K (W ⧸ L) := fun f hf ↦ Submodule.mapQ L L f (hL_inv f hf)
    let G_bar : Set (Module.End K (W ⧸ L)) := {g | ∃ f ∈ G, ∃ hf : f ∈ G, mapQ_of f hf = g}
    have hG_bar_comm : ∀ g₁ ∈ G_bar, ∀ g₂ ∈ G_bar, Commute g₁ g₂ := by
      rintro _ ⟨f₁, hf₁, _, rfl⟩ _ ⟨f₂, hf₂, _, rfl⟩
      refine LinearMap.ext fun q ↦ ?_
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective L q
      exact congrArg (fun g : Module.End K W ↦ Submodule.mkQ L (g x)) (hG_comm f₁ hf₁ f₂ hf₂).eq
    have hG_bar_nil : ∀ g ∈ G_bar, IsNilpotent g := by
      rintro _ ⟨f, hf, _, rfl⟩
      obtain ⟨N, hN⟩ := hG_nil f hf
      refine ⟨N, LinearMap.ext fun q ↦ ?_⟩
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective L q
      have hpow : ∀ r : ℕ, ((mapQ_of f hf ^ r) (Submodule.mkQ L x)) =
          Submodule.mkQ L ((f ^ r) x) := by
        intro r
        induction r with
        | zero => rfl
        | succ r ihr =>
          rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ihr]
          rfl
      rw [hpow, hN, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
    obtain ⟨b_bar, hb_bar⟩ := ih (W ⧸ L) hQ_dim G_bar hG_bar_comm hG_bar_nil
    let u : Fin k → W := fun j ↦ Classical.choose (Submodule.mkQ_surjective L (b_bar j))
    have hu : ∀ j : Fin k, Submodule.mkQ L (u j) = b_bar j := fun j ↦
      Classical.choose_spec (Submodule.mkQ_surjective L (b_bar j))
    let w : Fin (k + 1) → W := Fin.snoc u v_last
    have hw_li : LinearIndependent K w := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_castSucc] at hc
      simp only [w, Fin.snoc_castSucc, Fin.snoc_last] at hc
      have hq : Submodule.mkQ L
          ((∑ i : Fin k, c i.castSucc • u i) + c (Fin.last k) • v_last) = 0 := by
        rw [hc, map_zero]
      have hv_in_L : v_last ∈ L := Submodule.subset_span rfl
      rw [map_add, map_sum, map_smul, Submodule.mkQ_apply L v_last,
        (Submodule.Quotient.mk_eq_zero L).mpr hv_in_L, smul_zero, add_zero] at hq
      simp only [map_smul, hu] at hq
      have hc_cast : ∀ i : Fin k, c i.castSucc = 0 :=
        Fintype.linearIndependent_iff.mp b_bar.linearIndependent _ hq
      have hlast : c (Fin.last k) • v_last = 0 := by
        simpa [hc_cast] using hc
      have hc_last : c (Fin.last k) = 0 := (smul_eq_zero.mp hlast).resolve_right hv_ne
      intro r
      refine Fin.lastCases hc_last (fun i ↦ hc_cast i) r
    let b : Module.Basis (Fin (k + 1)) K W :=
      basisOfLinearIndependentOfCardEqFinrank hw_li (by simp [hm])
    have hb_apply : ∀ r : Fin (k + 1), b r = w r := fun r ↦
      coe_basisOfLinearIndependentOfCardEqFinrank hw_li (by simp [hm]) ▸ rfl
    refine ⟨b, fun f hf i j hij ↦ ?_⟩
    rw [LinearMap.toMatrix_apply, hb_apply j]
    revert hij
    refine Fin.lastCases ?_ (fun j₀ hij ↦ ?_) j
    · intro _
      simp [w, hv_ker f hf]
    · have hi_lt : i.1 < k := Nat.lt_of_le_of_lt hij j₀.isLt
      let i₀ : Fin k := ⟨i.1, hi_lt⟩
      have hi_eq : i = i₀.castSucc := Fin.ext rfl
      have hij₀ : i₀ ≤ j₀ := hij
      have hdecomp : f (u j₀) = ∑ r : Fin (k + 1), b.repr (f (u j₀)) r • b r :=
        (b.sum_repr (f (u j₀))).symm
      have hq := congrArg (Submodule.mkQ L) hdecomp
      have hv_in_L : v_last ∈ L := Submodule.subset_span rfl
      rw [map_sum, Fin.sum_univ_castSucc] at hq
      simp only [map_smul, hb_apply, w, Fin.snoc_castSucc, Fin.snoc_last, hu,
        Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr hv_in_L, smul_zero,
        add_zero] at hq
      have hlhs : Submodule.mkQ L (f (u j₀)) = mapQ_of f hf (b_bar j₀) := by
        rw [← hu j₀]
        rfl
      rw [← Submodule.mkQ_apply L (f (u j₀)), hlhs,
        ← b_bar.sum_repr (mapQ_of f hf (b_bar j₀))] at hq
      have hcoeff := Fintype.linearIndependent_iff.mp b_bar.linearIndependent
        (fun l ↦ b_bar.repr (mapQ_of f hf (b_bar j₀)) l - b.repr (f (u j₀)) l.castSucc)
        (by simp only [sub_smul, Finset.sum_sub_distrib, hq, sub_self]) i₀
      have hbar0 := hb_bar (mapQ_of f hf) ⟨f, hf, hf, rfl⟩ i₀ j₀ hij₀
      rw [LinearMap.toMatrix_apply] at hbar0
      have heq_coeff : b.repr (f (u j₀)) i₀.castSucc = b_bar.repr (mapQ_of f hf (b_bar j₀)) i₀ :=
        (sub_eq_zero.mp hcoeff).symm
      dsimp only [w]
      rw [hi_eq, Fin.snoc_castSucc, heq_coeff, hbar0]

end PrimaryAndNilpotent

/-! ### 2. Simultaneous block-triangular normal form over algebraically closed fields -/

section ComplexNormalForm

/-- The matrix of an endomorphism preserving a complementary pair of subspaces `V₁, V₂` in a
concatenated basis `(b₁, b₂)` is `fromBlocks` of the two restricted matrices. -/
theorem toMatrix_compl_basis_eq_fromBlocks {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {V₁ V₂ : Submodule K V} (hcompl : IsCompl V₁ V₂)
    {n₁ n₂ : ℕ} (b₁ : Module.Basis (Fin n₁) K V₁) (b₂ : Module.Basis (Fin n₂) K V₂)
    (f : Module.End K V) (hf₁ : ∀ x ∈ V₁, f x ∈ V₁) (hf₂ : ∀ x ∈ V₂, f x ∈ V₂) :
    let eV : (V₁ × V₂) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl V₁ V₂ hcompl
    let b : Module.Basis (Fin n₁ ⊕ Fin n₂) K V := (b₁.prod b₂).map eV
    LinearMap.toMatrix b b f =
      fromBlocks (LinearMap.toMatrix b₁ b₁ (f.restrict hf₁)) 0 0
        (LinearMap.toMatrix b₂ b₂ (f.restrict hf₂)) := by
  intro eV b
  ext (i | i) (j | j)
  · have h1 : eV ((b₁.prod b₂) (Sum.inl j)) = (b₁ j : V) := by
      simp [eV, Module.Basis.prod_apply]
    have h2 : f (b₁ j : V) = eV ((f.restrict hf₁) (b₁ j), 0) := by
      simp [eV]
    rw [LinearMap.toMatrix_apply, fromBlocks_apply₁₁, LinearMap.toMatrix_apply]
    change (b.repr (f (eV ((b₁.prod b₂) (Sum.inl j))))) (Sum.inl i) = _
    rw [h1, h2, Module.Basis.map_repr]
    simp [Module.Basis.prod_repr_inl]
  · have h1 : eV ((b₁.prod b₂) (Sum.inr j)) = (b₂ j : V) := by
      simp [eV, Module.Basis.prod_apply]
    have h2 : f (b₂ j : V) = eV (0, (f.restrict hf₂) (b₂ j)) := by
      simp [eV]
    rw [LinearMap.toMatrix_apply, fromBlocks_apply₁₂, _root_.Matrix.zero_apply]
    change (b.repr (f (eV ((b₁.prod b₂) (Sum.inr j))))) (Sum.inl i) = 0
    rw [h1, h2, Module.Basis.map_repr]
    simp [Module.Basis.prod_repr_inl]
  · have h1 : eV ((b₁.prod b₂) (Sum.inl j)) = (b₁ j : V) := by
      simp [eV, Module.Basis.prod_apply]
    have h2 : f (b₁ j : V) = eV ((f.restrict hf₁) (b₁ j), 0) := by
      simp [eV]
    rw [LinearMap.toMatrix_apply, fromBlocks_apply₂₁, _root_.Matrix.zero_apply]
    change (b.repr (f (eV ((b₁.prod b₂) (Sum.inl j))))) (Sum.inr i) = 0
    rw [h1, h2, Module.Basis.map_repr]
    simp [Module.Basis.prod_repr_inr]
  · have h1 : eV ((b₁.prod b₂) (Sum.inr j)) = (b₂ j : V) := by
      simp [eV, Module.Basis.prod_apply]
    have h2 : f (b₂ j : V) = eV (0, (f.restrict hf₂) (b₂ j)) := by
      simp [eV]
    rw [LinearMap.toMatrix_apply, fromBlocks_apply₂₂, LinearMap.toMatrix_apply]
    change (b.repr (f (eV ((b₁.prod b₂) (Sum.inr j))))) (Sum.inr i) = _
    rw [h1, h2, Module.Basis.map_repr]
    simp [Module.Basis.prod_repr_inr]

/-- Any pairwise commuting family of endomorphisms of a finite-dimensional vector space over an
algebraically closed field admits a basis in which every endomorphism belongs to
`PaperLib.Matrix.ayadiMarzouguiComplexSubring K η`. -/
theorem exists_basis_ayadiMarzouguiComplexSubring {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (F : Set (Module.End K V)) (hcomm : ∀ f ∈ F, ∀ g ∈ F, Commute f g) :
    ∃ (η : List ℕ) (_hη : η.sum = Module.finrank K V) (b : Module.Basis (Fin η.sum) K V),
      (∀ m ∈ η, 0 < m) ∧
      ∀ f ∈ F, LinearMap.toMatrix b b f ∈ ayadiMarzouguiComplexSubring K η := by
  classical
  suffices h : ∀ (n : ℕ) (W : Type _) [AddCommGroup W] [Module K W] [FiniteDimensional K W],
      Module.finrank K W = n →
      ∀ (G : Set (Module.End K W)), (∀ f ∈ G, ∀ g ∈ G, Commute f g) →
      ∃ (η : List ℕ) (_hη : η.sum = n) (b : Module.Basis (Fin η.sum) K W),
        (∀ m ∈ η, 0 < m) ∧
        ∀ f ∈ G, LinearMap.toMatrix b b f ∈ ayadiMarzouguiComplexSubring K η by
    exact h (Module.finrank K V) V rfl F hcomm
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ _ hn G hG_comm
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have : Subsingleton W := Module.finrank_zero_iff.mp hn
      have : IsEmpty (Fin ([] : List ℕ).sum) := inferInstanceAs (IsEmpty (Fin 0))
      refine ⟨[], rfl, Module.Basis.empty W, (fun _ hm ↦ nomatch hm), fun _ _ ↦ ?_⟩
      refine mem_ayadiMarzouguiComplexSubring.mpr ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, ?_⟩
      ext i; exact Fin.elim0 i
    · have : Nontrivial W := Module.finrank_pos_iff.mp (hn ▸ hn_pos)
      by_cases hsplit : ∃ f₀ ∈ G, ∃ p₁ p₂ : K[X],
          IsCoprime p₁ p₂ ∧ aeval f₀ (p₁ * p₂) = 0 ∧ aeval f₀ p₁ ≠ 0 ∧ aeval f₀ p₂ ≠ 0
      · obtain ⟨f₀, hf₀, p₁, p₂, hp, hkill, hp₁, hp₂⟩ := hsplit
        obtain ⟨hcompl, hne₁, _, hne₂, _, hinv₁, hinv₂⟩ :=
          isCompl_ker_aeval_of_isCoprime_of_commute G hG_comm hf₀ hp hkill hp₁ hp₂
        let W₁ := LinearMap.ker (aeval f₀ p₁)
        let W₂ := LinearMap.ker (aeval f₀ p₂)
        have hdim_sum : Module.finrank K W₁ + Module.finrank K W₂ = n := by
          rw [Submodule.finrank_add_eq_of_isCompl hcompl, hn]
        have hdim₁_pos : 0 < Module.finrank K W₁ :=
          Nat.pos_of_ne_zero fun h0 ↦ hne₁ (Submodule.finrank_eq_zero.mp h0)
        have hdim₂_pos : 0 < Module.finrank K W₂ :=
          Nat.pos_of_ne_zero fun h0 ↦ hne₂ (Submodule.finrank_eq_zero.mp h0)
        let G₁ : Set (Module.End K W₁) := {g | ∃ f ∈ G, ∃ h : ∀ x ∈ W₁, f x ∈ W₁, f.restrict h = g}
        let G₂ : Set (Module.End K W₂) := {g | ∃ f ∈ G, ∃ h : ∀ x ∈ W₂, f x ∈ W₂, f.restrict h = g}
        have hG₁_comm : ∀ g₁ ∈ G₁, ∀ g₂ ∈ G₁, Commute g₁ g₂ := by
          rintro _ ⟨f₁, hf₁, h₁, rfl⟩ _ ⟨f₂, hf₂, h₂, rfl⟩
          refine LinearMap.ext fun x ↦ Subtype.ext ?_
          have hc := hG_comm f₁ hf₁ f₂ hf₂
          exact LinearMap.congr_fun hc x.1
        have hG₂_comm : ∀ g₁ ∈ G₂, ∀ g₂ ∈ G₂, Commute g₁ g₂ := by
          rintro _ ⟨f₁, hf₁, h₁, rfl⟩ _ ⟨f₂, hf₂, h₂, rfl⟩
          refine LinearMap.ext fun x ↦ Subtype.ext ?_
          have hc := hG_comm f₁ hf₁ f₂ hf₂
          exact LinearMap.congr_fun hc x.1
        obtain ⟨η₁, hη₁, b₁, hpos₁, hb₁⟩ :=
          ih (Module.finrank K W₁) (by omega) W₁ rfl G₁ hG₁_comm
        obtain ⟨η₂, hη₂, b₂, hpos₂, hb₂⟩ :=
          ih (Module.finrank K W₂) (by omega) W₂ rfl G₂ hG₂_comm
        let eV : (W₁ × W₂) ≃ₗ[K] W := Submodule.prodEquivOfIsCompl W₁ W₂ hcompl
        let eIdx : Fin η₁.sum ⊕ Fin η₂.sum ≃ Fin (η₁ ++ η₂).sum :=
          finSumFinEquiv.trans (finCongr List.sum_append.symm)
        let b : Module.Basis (Fin (η₁ ++ η₂).sum) K W := ((b₁.prod b₂).map eV).reindex eIdx
        refine ⟨η₁ ++ η₂, by rw [List.sum_append, hη₁, hη₂, hdim_sum], b, ?_, fun f hf ↦ ?_⟩
        · intro m hm
          rcases List.mem_append.mp hm with hm₁ | hm₂
          · exact hpos₁ m hm₁
          · exact hpos₂ m hm₂
        · have hfb := toMatrix_compl_basis_eq_fromBlocks hcompl b₁ b₂ f (hinv₁ f hf) (hinv₂ f hf)
          have hmat : LinearMap.toMatrix b b f =
              reindex eIdx eIdx
                (fromBlocks (LinearMap.toMatrix b₁ b₁ (f.restrict (hinv₁ f hf))) 0 0
                  (LinearMap.toMatrix b₂ b₂ (f.restrict (hinv₂ f hf)))) := by
            have hre : LinearMap.toMatrix b b f =
                reindex eIdx eIdx
                  (LinearMap.toMatrix ((b₁.prod b₂).map eV) ((b₁.prod b₂).map eV) f) := by
              ext i j
              simp only [b, LinearMap.toMatrix_apply, Module.Basis.reindex_apply,
                Module.Basis.repr_reindex_apply, reindex_apply, submatrix_apply]
            rw [hre, hfb]
          rw [hmat]
          exact blockDiagListHom_append η₁ η₂ _
            (hb₁ _ ⟨f, hf, hinv₁ f hf, rfl⟩) _ (hb₂ _ ⟨f, hf, hinv₂ f hf, rfl⟩)
      · push Not at hsplit
        have hnil_shift : ∀ f ∈ G, ∃ lam : K, IsNilpotent (f - lam • 1) := by
          intro f hf
          let μ : K[X] := minpoly K f
          have hint : IsIntegral K f := Algebra.IsIntegral.isIntegral f
          have hμ_ne0 : μ ≠ 0 := minpoly.ne_zero hint
          have hμ_pos : 0 < μ.natDegree := minpoly.natDegree_pos hint
          have hμ_splits : μ.Splits := IsAlgClosed.splits μ
          obtain ⟨lam, hlam_root⟩ :=
            hμ_splits.exists_eval_eq_zero (natDegree_pos_iff_degree_pos.mp hμ_pos).ne'
          obtain ⟨q, hq_ndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd μ hμ_ne0 lam
          let k₁ := μ.rootMultiplicity lam
          have hk₁_pos : 0 < k₁ := (rootMultiplicity_pos hμ_ne0).mpr hlam_root
          let p₁ : K[X] := (X - C lam) ^ k₁
          have hq_ne0 : q ≠ 0 := right_ne_zero_of_mul (hq_ndvd.1 ▸ hμ_ne0)
          have hq_deg0 : q.natDegree = 0 := by
            by_contra hq_pos
            have hp₁_deg : p₁.natDegree = k₁ := by simp [p₁]
            have hμ_deg : μ.natDegree = k₁ + q.natDegree := by
              rw [hq_ndvd.1, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero lam)) hq_ne0, hp₁_deg]
            have hp₁_ne0 : aeval f p₁ ≠ 0 := fun h0 ↦ by
              have hd := minpoly.dvd K f h0
              have hle := natDegree_le_of_dvd hd (pow_ne_zero _ (X_sub_C_ne_zero lam))
              change μ.natDegree ≤ _ at hle
              omega
            have hq_ne0_eval : aeval f q ≠ 0 := fun h0 ↦ by
              have hd := minpoly.dvd K f h0
              have hle := natDegree_le_of_dvd hd hq_ne0
              change μ.natDegree ≤ _ at hle
              omega
            have hcop_p₁q : IsCoprime p₁ q :=
              IsCoprime.pow_left ((irreducible_X_sub_C lam).coprime_iff_not_dvd.mpr hq_ndvd.2)
            exact hq_ne0_eval (hsplit f hf p₁ q hcop_p₁q
              (by rw [← hq_ndvd.1]; exact minpoly.aeval K f) hp₁_ne0)
          have hq_eq1 : q = 1 := by
            have hqC := Polynomial.eq_C_of_natDegree_eq_zero hq_deg0
            have hlc := congrArg leadingCoeff hq_ndvd.1
            rw [(minpoly.monic hint).leadingCoeff, leadingCoeff_mul,
              ((monic_X_sub_C lam).pow k₁).leadingCoeff, one_mul, hqC, leadingCoeff_C] at hlc
            rw [hqC, ← hlc, map_one]
          have hμ_eq : μ = (X - C lam) ^ k₁ := by
            rw [hq_ndvd.1, hq_eq1, mul_one]
          refine ⟨lam, ⟨k₁, ?_⟩⟩
          have haev := minpoly.aeval K f
          change aeval f μ = 0 at haev
          rw [hμ_eq, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at haev
          exact haev
        let lam_of : ∀ f ∈ G, K := fun f hf ↦ Classical.choose (hnil_shift f hf)
        have hlam_nil : ∀ (f : Module.End K W) (hf : f ∈ G), IsNilpotent (f - lam_of f hf • 1) :=
          fun f hf ↦ Classical.choose_spec (hnil_shift f hf)
        let G_nil : Set (Module.End K W) := {g | ∃ f ∈ G, ∃ hf : f ∈ G, f - lam_of f hf • 1 = g}
        have hG_nil_comm : ∀ g₁ ∈ G_nil, ∀ g₂ ∈ G_nil, Commute g₁ g₂ := by
          rintro _ ⟨f₁, hf₁, _, rfl⟩ _ ⟨f₂, hf₂, _, rfl⟩
          exact ((hG_comm f₁ hf₁ f₂ hf₂).sub_right ((Commute.one_right f₁).smul_right _)).sub_left
            (((Commute.one_left f₂).smul_left _).sub_right
              (((Commute.one_left (1 : Module.End K W)).smul_left _).smul_right _))
        have hG_nil_nil : ∀ g ∈ G_nil, IsNilpotent g := by
          rintro _ ⟨f, hf, _, rfl⟩
          exact hlam_nil f hf
        obtain ⟨b₀, hb₀⟩ :=
          exists_basis_strictlyLowerTriangular_of_commute_of_isNilpotent G_nil
            hG_nil_comm hG_nil_nil
        let η : List ℕ := [n]
        have hη : η.sum = n := by simp [η]
        let b : Module.Basis (Fin η.sum) K W := b₀.reindex (finCongr (hn.trans hη.symm))
        refine ⟨η, hη, b, fun m hm ↦ ?_, fun f hf ↦ ?_⟩
        · simp only [η, List.mem_singleton] at hm
          exact hm ▸ hn_pos
        · let M_nil := LinearMap.toMatrix b₀ b₀ (f - lam_of f hf • 1)
          have hM_nil : ∀ i j : Fin (Module.finrank K W), i ≤ j → M_nil i j = 0 :=
            hb₀ _ ⟨f, hf, hf, rfl⟩
          have hM_f : LinearMap.toMatrix b₀ b₀ f = M_nil + lam_of f hf • (1 : Matrix _ _ K) := by
            dsimp [M_nil]
            rw [map_sub, map_smul, LinearMap.toMatrix_one, sub_add_cancel]
          let blk : ∀ k : Fin η.length, Matrix (Fin η[k]) (Fin η[k]) K := fun _ ↦
            reindex (finCongr (hn.trans (by simp [η])))
              (finCongr (hn.trans (by simp [η]))) (LinearMap.toMatrix b₀ b₀ f)
          refine mem_ayadiMarzouguiComplexSubring.mpr ⟨blk, fun k ↦ ?_, ?_⟩
          · rw [mem_constDiagLowerTriangularSubring]
            refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩
            · simp only [blk, reindex_apply, submatrix_apply, hM_f, _root_.Matrix.add_apply,
                _root_.Matrix.smul_apply, smul_eq_mul]
              rw [hM_nil _ _ hij.le, one_apply_ne (by simpa using hij.ne), mul_zero,
                add_zero]
            · simp only [blk, reindex_apply, submatrix_apply, hM_f, _root_.Matrix.add_apply,
                _root_.Matrix.smul_apply, smul_eq_mul]
              rw [hM_nil _ _ le_rfl, hM_nil _ _ le_rfl, one_apply_eq, one_apply_eq]
          · ext r s
            obtain ⟨⟨k, i⟩, rfl⟩ := (blockDiagIndexEquiv η).surjective r
            obtain ⟨⟨k', j⟩, rfl⟩ := (blockDiagIndexEquiv η).surjective s
            rcases k with ⟨_ | k, hk⟩
            swap
            · simp [η] at hk
            rcases k' with ⟨_ | k', hk'⟩
            swap
            · simp [η] at hk'
            rw [blockDiagListHom_apply_eq]
            simp only [blk, b, reindex_apply, submatrix_apply, LinearMap.toMatrix_apply,
              Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply]
            have hi_eq : (finCongr (hn.trans (by simp [η]))).symm i =
                (finCongr (hn.trans hη.symm)).symm
                  (blockDiagIndexEquiv η ⟨⟨0, hk⟩, i⟩) := by
              ext
              change i.1 = (finSigmaFinEquiv (⟨⟨0, hk⟩, i⟩ : Σ idx : Fin η.length, Fin η[idx])).1
              simp [finSigmaFinEquiv_apply]
            have hj_eq : (finCongr (hn.trans (by simp [η]))).symm j =
                (finCongr (hn.trans hη.symm)).symm
                  (blockDiagIndexEquiv η ⟨⟨0, hk'⟩, j⟩) := by
              ext
              change j.1 = (finSigmaFinEquiv (⟨⟨0, hk'⟩, j⟩ : Σ idx : Fin η.length, Fin η[idx])).1
              simp [finSigmaFinEquiv_apply]
            rw [hi_eq, hj_eq]

/-- **Simultaneous Block-Triangular Normal Form Over Algebraically Closed Fields**: for any
pairwise commuting family `F` of `n × n` matrices over an algebraically closed field `K`, there
exist a list `η` of positive integers summing to `n` and `P : GL (Fin n) K` conjugating every
`A ∈ F` into `PaperLib.Matrix.ayadiMarzouguiComplexSubring K η`. -/
theorem simultaneous_ayadiMarzouguiComplexSubring {K : Type*} [Field K] [IsAlgClosed K]
    (n : ℕ) (F : Set (Matrix (Fin n) (Fin n) K))
    (hcomm : ∀ A ∈ F, ∀ B ∈ F, A * B = B * A) :
    ∃ (η : List ℕ) (hη : η.sum = n) (P : GL (Fin n) K),
      (∀ m ∈ η, 0 < m) ∧
      ∀ A ∈ F,
        reindex (finCongr hη.symm) (finCongr hη.symm)
          (((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * A *
            (P : Matrix (Fin n) (Fin n) K)) ∈
            ayadiMarzouguiComplexSubring K η := by
  let F_end : Set (Module.End K (Fin n → K)) := {f | ∃ A ∈ F, A.mulVecLin = f}
  have hF_comm : ∀ f ∈ F_end, ∀ g ∈ F_end, Commute f g := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    refine LinearMap.ext fun v ↦ ?_
    ext i
    change (A.mulVec (B.mulVec v)) i = (B.mulVec (A.mulVec v)) i
    rw [_root_.Matrix.mulVec_mulVec, hcomm A hA B hB, ← _root_.Matrix.mulVec_mulVec]
  obtain ⟨η, hη_dim, b, hpos, hb⟩ := exists_basis_ayadiMarzouguiComplexSubring F_end hF_comm
  have hη : η.sum = n := hη_dim.trans ((Module.finrank_pi K).trans (Fintype.card_fin n))
  let e := Pi.basisFun K (Fin n)
  let b' : Module.Basis (Fin n) K (Fin n → K) := b.reindex (finCongr hη)
  let P : GL (Fin n) K :=
    ⟨e.toMatrix b', b'.toMatrix e, Module.Basis.toMatrix_mul_toMatrix_flip e b',
      Module.Basis.toMatrix_mul_toMatrix_flip b' e⟩
  refine ⟨η, hη, P, hpos, fun A hA ↦ ?_⟩
  have hconj : (((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * A *
      (P : Matrix (Fin n) (Fin n) K)) = LinearMap.toMatrix b' b' A.mulVecLin := by
    change b'.toMatrix e * A * e.toMatrix b' = LinearMap.toMatrix b' b' A.mulVecLin
    have hAe : A * e.toMatrix b' = LinearMap.toMatrix b' e A.mulVecLin := by
      ext r j
      simp only [_root_.Matrix.mul_apply, Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply, e,
        _root_.Matrix.mulVecLin_apply]
      rfl
    rw [mul_assoc, hAe]
    ext i j
    simp only [_root_.Matrix.mul_apply, Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
    calc
      ∑ k, b'.repr (e k) i * e.repr (A.mulVecLin (b' j)) k
          = (∑ k, e.repr (A.mulVecLin (b' j)) k • b'.repr (e k)) i := by
            simp [Finset.sum_apply, mul_comm]
      _ = b'.repr (∑ k, e.repr (A.mulVecLin (b' j)) k • e k) i := by
            rw [map_sum]; simp [map_smul]
      _ = b'.repr (A.mulVecLin (b' j)) i := by rw [e.sum_repr]
  have hreind : reindex (finCongr hη.symm) (finCongr hη.symm)
      (LinearMap.toMatrix b' b' A.mulVecLin) = LinearMap.toMatrix b b A.mulVecLin := by
    ext i j
    simp [b', LinearMap.toMatrix_apply]
  rw [hconj, hreind]
  exact hb A.mulVecLin ⟨A, hA, rfl⟩

/-- Specialization of `PaperLib.Matrix.simultaneous_ayadiMarzouguiComplexSubring` to any
commutative submonoid `G ≤ Matrix (Fin n) (Fin n) K` over an algebraically closed field `K`. -/
theorem simultaneous_ayadiMarzouguiComplexSubring_submonoid {K : Type*} [Field K] [IsAlgClosed K]
    (n : ℕ) (G : Submonoid (Matrix (Fin n) (Fin n) K))
    (hcomm : ∀ A ∈ G, ∀ B ∈ G, A * B = B * A) :
    ∃ (η : List ℕ) (hη : η.sum = n) (P : GL (Fin n) K),
      (∀ m ∈ η, 0 < m) ∧
      ∀ A ∈ G,
        reindex (finCongr hη.symm) (finCongr hη.symm)
          (((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * A *
            (P : Matrix (Fin n) (Fin n) K)) ∈
            ayadiMarzouguiComplexSubring K η :=
  simultaneous_ayadiMarzouguiComplexSubring n (G : Set (Matrix (Fin n) (Fin n) K)) hcomm

/-- Concrete witness over `ℂ`: two commuting upper-triangular `2 × 2` Jordan blocks conjugate
simultaneously into `PaperLib.Matrix.ayadiMarzouguiComplexSubring ℂ [2]` via coordinate reversal,
while not already lying in `PaperLib.Matrix.ayadiMarzouguiComplexSubring ℂ [2]`. -/
private theorem simultaneous_ayadiMarzouguiComplexSubring_two_complex_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      _root_.Matrix.of fun i j ↦ if i = j then 2 else if i = 0 ∧ j = 1 then 1 else 0
    let B : Matrix (Fin 2) (Fin 2) ℂ :=
      _root_.Matrix.of fun i j ↦ if i = j then 5 else if i = 0 ∧ j = 1 then 3 else 0
    let hsum : ([2] : List ℕ).sum = 2 := rfl
    let swapMat : Matrix (Fin 2) (Fin 2) ℂ := _root_.Matrix.of fun i j ↦ if i ≠ j then 1 else 0
    let P : GL (Fin 2) ℂ := ⟨swapMat, swapMat,
      by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [swapMat, _root_.Matrix.mul_apply, Fin.sum_univ_two],
      by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [swapMat, _root_.Matrix.mul_apply, Fin.sum_univ_two]⟩
    A * B = B * A ∧
      reindex (finCongr hsum.symm) (finCongr hsum.symm)
        (((P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * A *
          (P : Matrix (Fin 2) (Fin 2) ℂ)) ∈
          ayadiMarzouguiComplexSubring ℂ [2] ∧
      reindex (finCongr hsum.symm) (finCongr hsum.symm)
        (((P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * B *
          (P : Matrix (Fin 2) (Fin 2) ℂ)) ∈
          ayadiMarzouguiComplexSubring ℂ [2] ∧
      reindex (finCongr hsum.symm) (finCongr hsum.symm) A ∉
        ayadiMarzouguiComplexSubring ℂ [2] := by
  intro A B hsum swapMat P
  have hcomm : A * B = B * A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, _root_.Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hconj_mem (M : Matrix (Fin 2) (Fin 2) ℂ) (d s : ℂ)
      (hM : ∀ i j : Fin 2, M i j = if i = j then d else if i = 0 ∧ j = 1 then s else 0) :
      reindex (finCongr hsum.symm) (finCongr hsum.symm)
        (((P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * M *
          (P : Matrix (Fin 2) (Fin 2) ℂ)) ∈
          ayadiMarzouguiComplexSubring ℂ [2] := by
    let blk : ∀ k : Fin ([2] : List ℕ).length,
        Matrix (Fin ([2] : List ℕ)[k]) (Fin ([2] : List ℕ)[k]) ℂ := fun _ ↦
      reindex (finCongr (by simp)) (finCongr (by simp))
        (((P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * M *
          (P : Matrix (Fin 2) (Fin 2) ℂ))
    refine mem_ayadiMarzouguiComplexSubring.mpr ⟨blk, fun k ↦ ?_, ?_⟩
    · fin_cases k
      rw [mem_constDiagLowerTriangularSubring]
      refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;>
          simp [blk, P, swapMat, hM, _root_.Matrix.mul_apply, Fin.sum_univ_two] at hij ⊢
      · fin_cases i <;> fin_cases j <;>
          simp [blk, P, swapMat, hM, _root_.Matrix.mul_apply, Fin.sum_univ_two]
    · ext r s'
      obtain ⟨⟨k, i⟩, rfl⟩ := (blockDiagIndexEquiv [2]).surjective r
      obtain ⟨⟨k', j⟩, rfl⟩ := (blockDiagIndexEquiv [2]).surjective s'
      fin_cases k; fin_cases k'
      rw [blockDiagListHom_apply_eq]
      simp only [blk, reindex_apply, submatrix_apply]
      let si : Σ idx : Fin [2].length, Fin [2][idx] := ⟨⟨0, by simp⟩, i⟩
      let sj : Σ idx : Fin [2].length, Fin [2][idx] := ⟨⟨0, by simp⟩, j⟩
      have hi_eq : (finCongr (by simp)).symm i =
          (finCongr hsum.symm).symm (blockDiagIndexEquiv [2] si) := by
        ext
        change i.1 = (finSigmaFinEquiv si).1
        simp [si, finSigmaFinEquiv_apply]
      have hj_eq : (finCongr (by simp)).symm j =
          (finCongr hsum.symm).symm (blockDiagIndexEquiv [2] sj) := by
        ext
        change j.1 = (finSigmaFinEquiv sj).1
        simp [sj, finSigmaFinEquiv_apply]
      rw [hi_eq, hj_eq]
  refine ⟨hcomm, hconj_mem A 2 1 (fun _ _ ↦ rfl), hconj_mem B 5 3 (fun _ _ ↦ rfl), fun hbad ↦ ?_⟩
  obtain ⟨blocks, hblocks, heq⟩ := mem_ayadiMarzouguiComplexSubring.mp hbad
  let idx0 : Σ k : Fin [2].length, Fin [2][k] := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  let idx1 : Σ k : Fin [2].length, Fin [2][k] := ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
  have h01 := congr($heq (blockDiagIndexEquiv [2] idx0) (blockDiagIndexEquiv [2] idx1))
  rw [blockDiagListHom_apply_eq,
    (mem_constDiagLowerTriangularSubring.mp (hblocks ⟨0, by simp⟩)).1 ⟨0, by simp⟩ ⟨1, by simp⟩
      (by decide)] at h01
  simp only [reindex_apply, submatrix_apply] at h01
  have hidx0 : (finCongr hsum.symm).symm (blockDiagIndexEquiv [2] idx0) = (0 : Fin 2) := by
    ext
    change (finSigmaFinEquiv idx0).1 = (0 : Fin 2).1
    simp [idx0, finSigmaFinEquiv_apply]
  have hidx1 : (finCongr hsum.symm).symm (blockDiagIndexEquiv [2] idx1) = (1 : Fin 2) := by
    ext
    change (finSigmaFinEquiv idx1).1 = (1 : Fin 2).1
    simp [idx1, finSigmaFinEquiv_apply]
  rw [hidx0, hidx1] at h01
  simp [A] at h01

end ComplexNormalForm

end PaperLib.Matrix
