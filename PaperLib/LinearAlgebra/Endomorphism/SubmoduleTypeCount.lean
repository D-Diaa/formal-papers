module

public import PaperLib.LinearAlgebra.Endomorphism.PrimarySubmoduleCount
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.Data.ZMod.Basic

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.Coprime.Basic

/-!
# Similarity Class Types and Invariant Flag Polynomials

This module develops Green's similarity class types for linear endomorphisms over a field,
proves existence, conjugation invariance, and dimension consistency, and proves that over finite
fields the number of descending endomorphism-invariant flags of prescribed dimensions is a
universal integer polynomial in the field cardinality depending only on the similarity class type
and the dimension list.

## Main declarations

- `Module.End.PrimaryModule.exists_unique_subdiagram_of_submodule`: every $F[X]$-submodule of a
  primary module $M_{f, \lambda}$ ($f$ irreducible) is isomorphic to $M_{f, \mu}$ for a unique
  Young diagram $\mu$.
- `Module.End.SimilarityClassType`, `Module.End.SimilarityClassType.totalDim`,
  `Module.End.HasSimilarityClassType`: Green's similarity class types as multisets of pairs
  $(d, \lambda)$ with $d \in \mathbb{N}_{>0}$ and nonempty Young diagram $\lambda$.
- `Module.End.exists_hasSimilarityClassType`, `Module.End.hasSimilarityClassType_of_linearEquiv`,
  `Module.End.totalDim_eq_finrank_of_hasSimilarityClassType`: existence, intertwining invariance,
  and dimension identity $\mathrm{totalDim}(\tau) = \dim_F V$.
- `Module.End.invariantFlags`, `Module.End.invariantFlagPoly`,
  `Module.End.card_invariantFlags_eq_eval_invariantFlagPoly`: descending $\Delta$-invariant flags,
  the universal invariant flag polynomial $P_{\tau, \mathbf{d}}(X) \in \mathbb{Z}[X]$, and the
  finite-field counting theorem $|\mathrm{Flags}(\Delta, \mathbf{d})| = P_{\tau, \mathbf{d}}(|F|)$.
- `Module.End.natCard_invariantFlags_zero_zmod_two_fin_two`,
  `Module.End.natCard_invariantFlags_zero_zmod_two_fin_two_empty`: concrete examples over
  $\mathbb{F}_2^2$.
-/

public section

open scoped Polynomial DirectSum

namespace Module.End

section PrimaryModuleDecomposition

variable {F : Type*} [Field F]

private lemma exists_primaryModule_equiv_directSum {ι : Type*} [_root_.Finite ι]
    (f : Polynomial F) (k : ι → ℕ) :
    ∃ μ : YoungDiagram, Nonempty ((⨁ i : ι, F[X] ⧸ Ideal.span {f ^ k i}) ≃ₗ[F[X]]
      PrimaryModule F f μ) := by
  classical
  cases nonempty_fintype ι
  let r : ι → ι → Bool := fun i j ↦ decide (k j ≤ k i)
  let s : List ι := ((Finset.univ : Finset ι).filter (fun i ↦ 0 < k i)).toList.mergeSort r
  have hs_perm : s.Perm ((Finset.univ : Finset ι).filter (fun i ↦ 0 < k i)).toList :=
    List.mergeSort_perm _ _
  have hs_nodup : s.Nodup := hs_perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hs_mem : ∀ i : ι, i ∈ s ↔ 0 < k i := fun i ↦ by
    rw [hs_perm.mem_iff, Finset.mem_toList, Finset.mem_filter]; simp
  have hs_sorted : (s.map k).SortedGE := by
    have hpw := List.pairwise_mergeSort (le := r)
      (by intro a b c hab hbc; simp only [r, decide_eq_true_eq] at hab hbc ⊢; exact hbc.trans hab)
      (by intro a b; simp only [r, Bool.or_eq_true, decide_eq_true_eq]; exact le_total (k b) (k a))
      ((Finset.univ : Finset ι).filter (fun i ↦ 0 < k i)).toList
    rw [List.sortedGE_iff_pairwise, List.pairwise_map]
    exact hpw.imp fun hab ↦ of_decide_eq_true hab
  have hpos : ∀ x ∈ s.map k, 0 < x := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; exact (hs_mem i).mp hi
  let μ : YoungDiagram := YoungDiagram.ofRowLens (s.map k) hs_sorted
  have hcol0 : μ.colLen 0 = s.length := by
    simpa [μ] using YoungDiagram.rowLens_length_ofRowLens hpos
  have hrow : ∀ j : Fin (μ.colLen 0), μ.rowLen j = k (s.get (j.cast hcol0)) := fun j ↦ by
    simpa [μ] using
      YoungDiagram.rowLen_ofRowLens (hw := hs_sorted) ⟨j.val, by simp [← hcol0, j.isLt]⟩
  let eIdx : Fin (μ.colLen 0) ≃ {i : ι // 0 < k i} :=
    { toFun := fun j ↦ ⟨s.get (j.cast hcol0), (hs_mem _).mp (List.get_mem s _)⟩
      invFun := fun i ↦ (⟨s.idxOf i.1, by
          rw [hcol0]; exact List.idxOf_lt_length_iff.mpr ((hs_mem i.1).mpr i.2)⟩ : Fin (μ.colLen 0))
      left_inv := fun j ↦ Fin.ext (by
        change s.idxOf (s.get (j.cast hcol0)) = j.val
        exact List.Nodup.idxOf_getElem hs_nodup _ (by omega))
      right_inv := fun i ↦ Subtype.ext (by
        change s[s.idxOf i.1]'(List.idxOf_lt_length_iff.mpr ((hs_mem i.1).mpr i.2)) = i.1
        exact List.getElem_idxOf _) }
  have hrow_idx : ∀ j : Fin (μ.colLen 0), k (eIdx j).1 = μ.rowLen j := fun j ↦ (hrow j).symm
  have hrow_symm : ∀ (i : ι) (hi : 0 < k i), μ.rowLen (eIdx.symm ⟨i, hi⟩) = k i := fun i hi ↦ by
    rw [← hrow_idx, eIdx.apply_symm_apply]
  let ePi : (∀ i : ι, F[X] ⧸ Ideal.span {f ^ k i}) ≃ₗ[F[X]]
      ∀ j : Fin (μ.colLen 0), F[X] ⧸ Ideal.span {f ^ (μ.rowLen j)} :=
    { toFun := fun x j ↦
        Submodule.quotEquivOfEq _ _ (by rw [hrow_idx j]) (x (eIdx j).1)
      invFun := fun y i ↦
        if hi : 0 < k i then
          Submodule.quotEquivOfEq _ _ (by rw [hrow_symm i hi]) (y (eIdx.symm ⟨i, hi⟩))
        else 0
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, map_smul]
      left_inv := fun x ↦ funext fun i ↦ by
        dsimp only
        by_cases hi : 0 < k i
        · simp only [hi, ↓reduceDIte]
          have hcomp : ∀ (i' : ι) (_ : i' = i)
              (e1 : Ideal.span {f ^ k i'} = Ideal.span {f ^ μ.rowLen (eIdx.symm ⟨i, hi⟩)})
              (e2 : Ideal.span {f ^ μ.rowLen (eIdx.symm ⟨i, hi⟩)} = Ideal.span {f ^ k i}),
              Submodule.quotEquivOfEq _ _ e2 (Submodule.quotEquivOfEq _ _ e1 (x i')) = x i := by
            rintro i' rfl _ _
            obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (x i')
            rw [← hg]; rfl
          exact hcomp _ (congrArg Subtype.val (eIdx.apply_symm_apply _)) _ _
        · simp only [hi, ↓reduceDIte]
          have hk0 : k i = 0 := Nat.eq_zero_of_not_pos hi
          have htop : Ideal.span ({f ^ k i} : Set F[X]) = ⊤ := by
            rw [hk0, pow_zero, Ideal.span_singleton_one]
          obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (x i)
          rw [← hg]
          exact (Ideal.Quotient.eq_zero_iff_mem.mpr (htop ▸ Submodule.mem_top)).symm
      right_inv := fun y ↦ funext fun j ↦ by
        dsimp only
        have hi : 0 < k (eIdx j).1 := (eIdx j).2
        simp only [hi, ↓reduceDIte]
        have hcomp : ∀ (j' : Fin (μ.colLen 0)) (_ : j' = j)
            (e1 : Ideal.span {f ^ μ.rowLen j'} = Ideal.span {f ^ k (eIdx j).1})
            (e2 : Ideal.span {f ^ k (eIdx j).1} = Ideal.span {f ^ μ.rowLen j}),
            Submodule.quotEquivOfEq _ _ e2 (Submodule.quotEquivOfEq _ _ e1 (y j')) = y j := by
          rintro j' rfl _ _
          obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (y j')
          rw [← hg]; rfl
        exact hcomp _ (eIdx.symm_apply_apply j) _ _ }
  refine ⟨μ, ⟨(DFinsupp.linearEquivFunOnFintype.trans ePi).trans (PrimaryModule.equivPi f μ).symm⟩⟩

/-- Every $F[X]$-submodule of a primary module `PrimaryModule F f lam` (with $f$ irreducible) is
isomorphic to `PrimaryModule F f μ` for a unique Young diagram $\mu$. -/
theorem PrimaryModule.exists_unique_subdiagram_of_submodule {f : Polynomial F} (hf : Irreducible f)
    (lam : YoungDiagram) (N : Submodule F[X] (PrimaryModule F f lam)) :
    ∃! μ : YoungDiagram, Nonempty (N ≃ₗ[F[X]] PrimaryModule F f μ) := by
  have : FiniteDimensional F (PrimaryModule F f lam) :=
    PrimaryModule.finiteDimensional hf.ne_zero lam
  have : FiniteDimensional F N :=
    FiniteDimensional.finiteDimensional_submodule (N.restrictScalars F)
  have : Module.Finite F[X] N := Module.Finite.of_restrictScalars_finite F F[X] N
  have htor : Module.IsTorsion' N (Submonoid.powers f) := fun ⟨x, _⟩ ↦
    ⟨⟨f ^ lam.rowLen 0, lam.rowLen 0, rfl⟩,
      Subtype.ext (PrimaryModule.smul_pow_rowLen_eq_zero f lam x)⟩
  obtain ⟨d, k, ⟨e1⟩⟩ := Module.torsion_by_prime_power_decomposition hf htor
  obtain ⟨μ, ⟨e2⟩⟩ := exists_primaryModule_equiv_directSum f k
  refine ⟨μ, ⟨e1.trans e2⟩, fun ν ⟨eν⟩ ↦ ?_⟩
  exact PrimaryModule.eq_of_linearEquiv hf (eν.symm.trans (e1.trans e2))

end PrimaryModuleDecomposition

section SimilarityClassTypes

/-- Green's similarity class type of an endomorphism: a finite multiset of pairs $(d, \lambda)$
recording the degree $d \in \mathbb{N}_{>0}$ of each monic irreducible elementary divisor and the
nonempty Young diagram $\lambda$ of its primary component. -/
abbrev SimilarityClassType := Multiset (ℕ+ × {μ : YoungDiagram // μ ≠ ⊥})

/-- The total vector-space dimension encoded by a similarity class type $\tau$:
$\sum_{(d, \lambda) \in \tau} d \cdot |\lambda|$. -/
@[expose] def SimilarityClassType.totalDim (τ : SimilarityClassType) : ℕ :=
  (τ.map (fun p ↦ (p.1 : ℕ) * p.2.1.card)).sum

/-- Unfolding identity for `SimilarityClassType.totalDim`. -/
lemma SimilarityClassType.totalDim_def (τ : SimilarityClassType) :
    τ.totalDim = (τ.map (fun p ↦ (p.1 : ℕ) * p.2.1.card)).sum := rfl

@[simp] lemma SimilarityClassType.totalDim_zero :
    SimilarityClassType.totalDim 0 = 0 := rfl

@[simp] lemma SimilarityClassType.totalDim_cons (p : ℕ+ × {μ : YoungDiagram // μ ≠ ⊥})
    (τ : SimilarityClassType) :
    SimilarityClassType.totalDim (p ::ₘ τ) = (p.1 : ℕ) * p.2.1.card + τ.totalDim := by
  simp [totalDim_def]

@[simp] lemma SimilarityClassType.totalDim_add (τ₁ τ₂ : SimilarityClassType) :
    SimilarityClassType.totalDim (τ₁ + τ₂) = τ₁.totalDim + τ₂.totalDim := by
  simp [totalDim_def]

/-- An endomorphism $\Delta \in \mathrm{End}_F(V)$ has similarity class type $\tau$ if the
associated $F[X]$-module `Module.AEval F V Δ` decomposes as a finite product of primary modules
$\prod_{s < m} M_{f_s, \lambda_s}$ over distinct monic irreducible polynomials $f_s \in F[X]$
with nonempty Young diagrams $\lambda_s$ whose multiset of $(\deg f_s, \lambda_s)$ equals $\tau$. -/
@[expose] def HasSimilarityClassType {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Δ : Module.End F V) (τ : SimilarityClassType) : Prop :=
  ∃ (m : ℕ) (f : Fin m → Polynomial F) (lam : Fin m → {μ : YoungDiagram // μ ≠ ⊥}),
    Function.Injective f ∧
    ∃ (hf : ∀ s, (f s).Monic ∧ Irreducible (f s)),
      τ = Multiset.ofList
          (List.ofFn (fun s ↦ (⟨(f s).natDegree, (hf s).2.natDegree_pos⟩, lam s))) ∧
      Nonempty (Module.AEval F V Δ ≃ₗ[Polynomial F] ∀ s : Fin m, PrimaryModule F (f s) (lam s).1)

/-- If $\Delta \in \mathrm{End}_F(V)$ has similarity class type $\tau$, then
$\mathrm{totalDim}(\tau) = \dim_F V$. -/
theorem totalDim_eq_finrank_of_hasSimilarityClassType {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {Δ : Module.End F V} {τ : SimilarityClassType} (hτ : HasSimilarityClassType Δ τ) :
    τ.totalDim = Module.finrank F V := by
  obtain ⟨m, f, lam, _, hf, rfl, ⟨e⟩⟩ := hτ
  have hfd : ∀ s : Fin m, FiniteDimensional F (PrimaryModule F (f s) (lam s).1) := fun s ↦
    PrimaryModule.finiteDimensional (hf s).2.ne_zero (lam s).1
  rw [(Module.AEval.of F V Δ).finrank_eq, (e.restrictScalars F).finrank_eq,
    Module.finrank_pi_fintype]
  simp_rw [PrimaryModule.finrank_eq (hf _).2.ne_zero]
  rw [SimilarityClassType.totalDim_def, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn,
    List.sum_ofFn]
  rfl

/-- Similarity class type is invariant under intertwining linear equivalences $e : V \simeq_F W$
satisfying $e \circ \Delta_1 = \Delta_2 \circ e$. -/
theorem hasSimilarityClassType_of_linearEquiv {F V W : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddCommGroup W] [Module F W] {Δ₁ : Module.End F V} {Δ₂ : Module.End F W}
    (e : V ≃ₗ[F] W) (he : ∀ v, e (Δ₁ v) = Δ₂ (e v)) (τ : SimilarityClassType) :
    HasSimilarityClassType Δ₁ τ ↔ HasSimilarityClassType Δ₂ τ := by
  let eAE : Module.AEval F V Δ₁ ≃ₗ[F[X]] Module.AEval F W Δ₂ :=
    LinearEquiv.ofAEval Δ₁ (e.trans (Module.AEval.of F W Δ₂)) fun v ↦ by
      change Module.AEval.of F W Δ₂ (e (Δ₁ v)) =
        (Polynomial.X : F[X]) • Module.AEval.of F W Δ₂ (e v)
      rw [he v, Module.AEval.X_smul_of]; rfl
  refine ⟨fun ⟨m, f, lam, hinj, hf, hτ, ⟨e₁⟩⟩ ↦ ⟨m, f, lam, hinj, hf, hτ, ⟨eAE.symm.trans e₁⟩⟩,
    fun ⟨m, f, lam, hinj, hf, hτ, ⟨e₂⟩⟩ ↦ ⟨m, f, lam, hinj, hf, hτ, ⟨eAE.trans e₂⟩⟩⟩

/-- Every linear endomorphism $\Delta$ of a finite-dimensional vector space $V$ over a field $F$
admits a similarity class type $\tau$. -/
theorem exists_hasSimilarityClassType {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (Δ : Module.End F V) : ∃ τ, HasSimilarityClassType Δ τ := by
  have htor : Module.IsTorsion F[X] (Module.AEval F V Δ) := fun x ↦
    ⟨⟨Δ.charpoly, mem_nonZeroDivisors_of_ne_zero Δ.charpoly_monic.ne_zero⟩,
      (Module.AEval.of F V Δ).symm.injective (by simp [LinearMap.aeval_self_charpoly])⟩
  obtain ⟨ι, hfin, p, hp, e, ⟨eDS⟩⟩ := Module.equiv_directSum_of_isTorsion (R := F[X]) htor
  classical
  let q : ι → Polynomial F := fun i ↦ p i * Polynomial.C (p i).leadingCoeff⁻¹
  have hu : ∀ i, IsUnit (Polynomial.C (p i).leadingCoeff⁻¹) := fun i ↦
    Polynomial.isUnit_C.mpr
      (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hp i).ne_zero)).isUnit
  have hq_monic : ∀ i, (q i).Monic := fun i ↦
    Polynomial.monic_mul_leadingCoeff_inv (hp i).ne_zero
  have hq_irr : ∀ i, Irreducible (q i) := fun i ↦
    (associated_mul_unit_right (p i) _ (hu i)).irreducible_iff.mp (hp i)
  have hspan_eq : ∀ i, Ideal.span ({p i ^ e i} : Set F[X]) = Ideal.span {q i ^ e i} := fun i ↦ by
    apply Ideal.span_singleton_eq_span_singleton.mpr
    exact ⟨((hu i).pow (e i)).unit, by simp only [IsUnit.unit_spec, q, mul_pow]⟩
  let ιPos := {i : ι // 0 < e i}
  let S : Finset (Polynomial F) := (Finset.univ : Finset ιPos).image (fun i ↦ q i.1)
  let eFin : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let f : Fin S.card → Polynomial F := fun s ↦ (eFin s).1
  have hf_inj : Function.Injective f := Subtype.val_injective.comp eFin.injective
  have hf_prop : ∀ s, (f s).Monic ∧ Irreducible (f s) := fun s ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (eFin s).2
    change (eFin s).1.Monic ∧ Irreducible (eFin s).1
    rw [← hi]
    exact ⟨hq_monic i.1, hq_irr i.1⟩
  have hfib_equiv : ∀ s : Fin S.card,
      ∃ μ : {μ : YoungDiagram // μ ≠ ⊥},
        Nonempty ((⨁ i : {i : ιPos // q i.1 = f s}, F[X] ⧸ Ideal.span {f s ^ e i.1.1}) ≃ₗ[F[X]]
          PrimaryModule F (f s) μ.1) := fun s ↦ by
    obtain ⟨μ, ⟨eμ⟩⟩ := exists_primaryModule_equiv_directSum (f s)
      (fun i : {i : ιPos // q i.1 = f s} ↦ e i.1.1)
    have hμ_ne : μ ≠ ⊥ := by
      intro hbot
      obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp (eFin s).2
      have h1ne : (Ideal.Quotient.mk (Ideal.span ({f s ^ e i₀.1} : Set F[X])) 1 :
          F[X] ⧸ Ideal.span {f s ^ e i₀.1}) ≠ 0 := by
        intro h0
        have hmem : (1 : F[X]) ∈ Ideal.span ({f s ^ e i₀.1} : Set F[X]) :=
          Ideal.Quotient.eq_zero_iff_mem.mp h0
        have hdvd : f s ^ e i₀.1 ∣ 1 := Ideal.mem_span_singleton.mp hmem
        have hpow_u : IsUnit (f s ^ e i₀.1) := isUnit_of_dvd_one hdvd
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero i₀.2.ne'
        rw [hn, pow_succ] at hpow_u
        exact (hf_prop s).2.not_isUnit (isUnit_of_mul_isUnit_right hpow_u)
      let x₀ : ⨁ i : {i : ιPos // q i.1 = f s}, F[X] ⧸ Ideal.span {f s ^ e i.1.1} :=
        DFinsupp.single ⟨i₀, hi₀⟩ (Ideal.Quotient.mk _ 1)
      have hx₀ : x₀ ≠ 0 := DFinsupp.single_ne_zero.mpr h1ne
      have heq0 : eμ x₀ = 0 := by
        ext ⟨j, hj⟩
        have hcol : μ.colLen 0 = 0 := by
          rw [hbot, YoungDiagram.colLen, Nat.find_eq_zero]; exact YoungDiagram.notMem_bot (0, 0)
        omega
      exact hx₀ (eμ.injective (by rw [heq0, map_zero]))
    exact ⟨⟨μ, hμ_ne⟩, ⟨eμ⟩⟩
  let lam : Fin S.card → {μ : YoungDiagram // μ ≠ ⊥} := fun s ↦ (hfib_equiv s).choose
  let e1 : (⨁ i : ι, F[X] ⧸ Ideal.span {p i ^ e i}) ≃ₗ[F[X]]
      ∀ i : ιPos, F[X] ⧸ Ideal.span {q i.1 ^ e i.1} :=
    DFinsupp.linearEquivFunOnFintype.trans
      { toFun := fun x i ↦ Submodule.quotEquivOfEq _ _ (hspan_eq i.1) (x i.1)
        invFun := fun y i ↦
          if hi : 0 < e i then (Submodule.quotEquivOfEq _ _ (hspan_eq i)).symm (y ⟨i, hi⟩) else 0
        map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
        map_smul' := fun _ _ ↦ funext fun _ ↦ by
          simp only [RingHom.id_apply, Pi.smul_apply, map_smul]
        left_inv := fun x ↦ funext fun i ↦ by
          by_cases hi : 0 < e i
          · simp [hi]
          · simp only [hi, ↓reduceDIte]
            have he0 : e i = 0 := Nat.eq_zero_of_not_pos hi
            have htop : Ideal.span ({p i ^ e i} : Set F[X]) = ⊤ := by
              rw [he0, pow_zero, Ideal.span_singleton_one]
            obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (x i)
            rw [← hg]
            exact (Ideal.Quotient.eq_zero_iff_mem.mpr (htop ▸ Submodule.mem_top)).symm
        right_inv := fun y ↦ funext fun ⟨i, hi⟩ ↦ by simp [hi] }
  let eSplitPi : (∀ i : ιPos, F[X] ⧸ Ideal.span {q i.1 ^ e i.1}) ≃ₗ[F[X]]
      ∀ s : Fin S.card, ∀ i : {i : ιPos // q i.1 = f s}, F[X] ⧸ Ideal.span {f s ^ e i.1.1} :=
    { toFun := fun y s i ↦ Submodule.quotEquivOfEq _ _ (by rw [i.2]) (y i.1)
      invFun := fun z i ↦
        let elt : S := ⟨q i.1, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        let s : Fin S.card := eFin.symm elt
        have hs : q i.1 = f s := (congrArg Subtype.val (eFin.apply_symm_apply elt)).symm
        Submodule.quotEquivOfEq _ _ (by rw [hs]) (z s ⟨i, hs⟩)
      map_add' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, map_smul]
      left_inv := fun y ↦ funext fun i ↦ by
        dsimp only
        obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (y i)
        rw [← hg]; rfl
      right_inv := fun z ↦ funext fun s ↦ funext fun ⟨i, hi⟩ ↦ by
        let s' : Fin S.card := eFin.symm ⟨q i.1, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        have hs' : s' = s := eFin.injective (Subtype.ext (by
          change (eFin s').1 = (eFin s).1
          exact (congrArg Subtype.val (eFin.apply_symm_apply _)).trans hi))
        have hcomp : ∀ (t : Fin S.card) (_ : t = s) (ht : q i.1 = f t)
            (e1 : Ideal.span {f t ^ e i.1} = Ideal.span {q i.1 ^ e i.1})
            (e2 : Ideal.span {q i.1 ^ e i.1} = Ideal.span {f s ^ e i.1}),
            Submodule.quotEquivOfEq _ _ e2 (Submodule.quotEquivOfEq _ _ e1 (z t ⟨i, ht⟩)) =
              z s ⟨i, hi⟩ := by
          rintro t rfl ht _ _
          obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (z t ⟨i, hi⟩)
          rw [← hg]; rfl
        exact hcomp s' hs' _ _ _ }
  let eSplit : (∀ i : ιPos, F[X] ⧸ Ideal.span {q i.1 ^ e i.1}) ≃ₗ[F[X]]
      ∀ s : Fin S.card, ⨁ i : {i : ιPos // q i.1 = f s}, F[X] ⧸ Ideal.span {f s ^ e i.1.1} :=
    eSplitPi.trans (LinearEquiv.piCongrRight fun _ ↦ DFinsupp.linearEquivFunOnFintype.symm)
  let eProd : (∀ s : Fin S.card, ⨁ i : {i : ιPos // q i.1 = f s},
      F[X] ⧸ Ideal.span {f s ^ e i.1.1}) ≃ₗ[F[X]]
      ∀ s : Fin S.card, PrimaryModule F (f s) (lam s).1 :=
    LinearEquiv.piCongrRight fun s ↦ (hfib_equiv s).choose_spec.some
  exact ⟨Multiset.ofList
      (List.ofFn fun s ↦ (⟨(f s).natDegree, (hf_prop s).2.natDegree_pos⟩, lam s)),
    S.card, f, lam, hf_inj, hf_prop, rfl, ⟨eDS.trans (e1.trans (eSplit.trans eProd))⟩⟩

end SimilarityClassTypes

section InvariantFlagsDef

/-- The set of descending $\Delta$-invariant flags of subspaces of $V$ with prescribed
dimensions `dims`: a tuple `W : Fin dims.length → Submodule F V` satisfies
`W ∈ invariantFlags Δ dims` iff each `W i` is $\Delta$-invariant, has `Module.finrank` equal
to `dims.get i`, and `i ≤ j → W j ≤ W i`. Intended for finite-dimensional spaces $V$ (since
`Module.finrank` returns `0` on infinite-dimensional subspaces). -/
@[expose] def invariantFlags {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Δ : Module.End F V) (dims : List ℕ) : Set (Fin dims.length → Submodule F V) :=
  {W | (∀ i, (W i).map Δ ≤ W i) ∧ (∀ i, Module.finrank F (W i) = dims.get i) ∧
    (∀ i j, i ≤ j → W j ≤ W i)}

@[simp] lemma mem_invariantFlags {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {Δ : Module.End F V} {dims : List ℕ} {W : Fin dims.length → Submodule F V} :
    W ∈ invariantFlags Δ dims ↔
      (∀ i, (W i).map Δ ≤ W i) ∧ (∀ i, Module.finrank F (W i) = dims.get i) ∧
        (∀ i j, i ≤ j → W j ≤ W i) := Iff.rfl

private noncomputable def subDiagrams (lam : YoungDiagram) : Finset YoungDiagram := by
  classical
  exact (lam.cells.powerset.filter fun s : Finset (ℕ × ℕ) ↦
    IsLowerSet (s : Set (ℕ × ℕ))).attach.image fun ⟨s, hs⟩ ↦ ⟨s, (Finset.mem_filter.mp hs).2⟩

private lemma mem_subDiagrams {lam μ : YoungDiagram} : μ ∈ subDiagrams lam ↔ μ ≤ lam := by
  classical
  simp only [subDiagrams, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun ⟨s, ⟨hs_sub, _⟩, hμ⟩ ↦ ?_,
    fun hle ↦ ⟨μ.cells, ⟨fun _ hc ↦ hle hc, μ.isLowerSet⟩, by cases μ; rfl⟩⟩
  rw [← hμ]; exact fun _ hc ↦ hs_sub hc

private noncomputable def filterNonBot
    (L : List (ℕ+ × {μ : YoungDiagram // μ ≠ ⊥})) (μ : Fin L.length → YoungDiagram) :
    List (ℕ+ × {μ : YoungDiagram // μ ≠ ⊥}) :=
  (List.finRange L.length).filterMap fun i ↦
    @dite _ (μ i ≠ ⊥) (Classical.propDecidable _)
      (fun h ↦ some ((L.get i).1, ⟨μ i, h⟩)) (fun _ ↦ none)

private noncomputable def invariantFlagPolyList :
    List (ℕ+ × {μ : YoungDiagram // μ ≠ ⊥}) → List ℕ → Polynomial ℤ
  | _, [] => 1
  | L, d :: ds =>
      ∑ μ ∈ (Fintype.piFinset fun i : Fin L.length ↦ subDiagrams (L.get i).2.1).filter
          (fun μ ↦ (∑ i : Fin L.length, ((L.get i).1 : ℕ) * (μ i).card) = d),
        (∏ i : Fin L.length,
          (primarySubmodPoly (L.get i).2.1 (μ i)).comp (Polynomial.X ^ ((L.get i).1 : ℕ))) *
        invariantFlagPolyList (filterNonBot L μ) ds

private lemma exists_equiv_of_perm {α : Type*} {L₁ L₂ : List α} (h : L₁.Perm L₂) :
    ∃ σ : Fin L₁.length ≃ Fin L₂.length, ∀ i, L₂.get (σ i) = L₁.get i := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i ↦ i.elim0⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    refine ⟨{ toFun := Fin.cases 0 fun i ↦ (σ i).succ
              invFun := Fin.cases 0 fun i ↦ (σ.symm i).succ
              left_inv := Fin.cases rfl fun i ↦ by simp
              right_inv := Fin.cases rfl fun i ↦ by simp },
      Fin.cases rfl fun i ↦ by simpa using hσ i⟩
  | swap x y l =>
    refine ⟨{ toFun := fun i ↦ if i.val = 0 then ⟨1, by simp⟩
                  else if i.val = 1 then ⟨0, by simp⟩ else i
              invFun := fun i ↦ if i.val = 0 then ⟨1, by simp⟩
                  else if i.val = 1 then ⟨0, by simp⟩ else i
              left_inv := fun i ↦ by rcases i with ⟨_ | _ | n, hn⟩ <;> simp
              right_inv := fun i ↦ by rcases i with ⟨_ | _ | n, hn⟩ <;> simp },
      fun i ↦ by rcases i with ⟨_ | _ | n, hn⟩ <;> simp⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨σ₁, hσ₁⟩ := ih₁; obtain ⟨σ₂, hσ₂⟩ := ih₂
    exact ⟨σ₁.trans σ₂, fun i ↦ (hσ₂ (σ₁ i)).trans (hσ₁ i)⟩

private lemma filterNonBot_perm {L₁ L₂ : List (ℕ+ × {μ : YoungDiagram // μ ≠ ⊥})}
    (σ : Fin L₁.length ≃ Fin L₂.length) (hσ : ∀ i, L₂.get (σ i) = L₁.get i)
    (μ : Fin L₁.length → YoungDiagram) :
    (filterNonBot L₁ μ).Perm (filterNonBot L₂ (fun j ↦ μ (σ.symm j))) := by
  have hperm_fin : ((List.finRange L₁.length).map σ).Perm (List.finRange L₂.length) := by
    rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map σ.injective)
      (List.nodup_finRange _)]
    intro j; simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨σ.symm j, σ.apply_symm_apply j⟩
  have hcomp : filterNonBot L₁ μ =
      ((List.finRange L₁.length).map σ).filterMap fun j ↦
        @dite _ (μ (σ.symm j) ≠ ⊥) (Classical.propDecidable _)
          (fun h ↦ some ((L₂.get j).1, ⟨μ (σ.symm j), h⟩)) (fun _ ↦ none) := by
    rw [filterNonBot, List.filterMap_map]
    congr 1; funext i
    simp only [Function.comp_apply]
    generalize hj : σ.symm (σ i) = i'
    have hi' : i' = i := hj.symm.trans (σ.symm_apply_apply i)
    cases hi'; rw [hσ i]
  rw [hcomp]
  exact hperm_fin.filterMap _

private lemma invariantFlagPolyList_perm {L₁ L₂ : List (ℕ+ × {μ : YoungDiagram // μ ≠ ⊥})}
    (h : L₁.Perm L₂) (dims : List ℕ) :
    invariantFlagPolyList L₁ dims = invariantFlagPolyList L₂ dims := by
  induction dims generalizing L₁ L₂ with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨σ, hσ⟩ := exists_equiv_of_perm h
    classical
    simp only [invariantFlagPolyList]
    refine Finset.sum_bij (fun μ _ j ↦ μ (σ.symm j)) ?_ ?_ ?_ ?_
    · intro μ hμ
      simp only [Finset.mem_filter, Fintype.mem_piFinset, mem_subDiagrams] at hμ ⊢
      refine ⟨fun j ↦ ?_, ?_⟩
      · have h1 := hμ.1 (σ.symm j); rwa [← hσ (σ.symm j), σ.apply_symm_apply] at h1
      · rw [← hμ.2]
        exact (Fintype.sum_equiv σ _ _ fun i ↦ by rw [hσ i, σ.symm_apply_apply]).symm
    · intro μ₁ _ μ₂ _ heq; funext i
      simpa using congrFun heq (σ i)
    · intro ν hν
      simp only [Finset.mem_filter, Fintype.mem_piFinset, mem_subDiagrams] at hν
      refine ⟨fun i ↦ ν (σ i), ?_, funext fun j ↦ by simp⟩
      simp only [Finset.mem_filter, Fintype.mem_piFinset, mem_subDiagrams]
      refine ⟨fun i ↦ ?_, ?_⟩
      · have h1 := hν.1 (σ i); rwa [hσ i] at h1
      · rw [← hν.2]
        exact Fintype.sum_equiv σ _ _ fun i ↦ by rw [hσ i]
    · intro μ _
      congr 1
      · exact Fintype.prod_equiv σ _ _ fun i ↦ by dsimp only; rw [hσ i, σ.symm_apply_apply]
      · exact ih (filterNonBot_perm σ hσ μ)

end InvariantFlagsDef

/-- The universal invariant flag polynomial $P_{\tau, \mathbf{d}}(X) \in \mathbb{Z}[X]$ associated
to a similarity class type $\tau$ and a list of flag dimensions $\mathbf{d}$, depending only on
$\tau$ and $\mathbf{d}$. -/
noncomputable def invariantFlagPoly (τ : SimilarityClassType) (dims : List ℕ) : Polynomial ℤ :=
  Quot.liftOn τ (fun L ↦ invariantFlagPolyList L dims) fun _ _ h ↦ invariantFlagPolyList_perm h dims

private lemma invariantFlagPoly_ofList (L : List (ℕ+ × {μ : YoungDiagram // μ ≠ ⊥}))
    (dims : List ℕ) :
    invariantFlagPoly (Multiset.ofList L) dims = invariantFlagPolyList L dims := rfl

@[simp] lemma invariantFlagPoly_nil (τ : SimilarityClassType) : invariantFlagPoly τ [] = 1 :=
  Quot.inductionOn τ fun _ ↦ rfl

section InvariantFlagPolynomiality

variable {F : Type*} [Field F]

private lemma pi_submodule_eq_pi {m : ℕ} {f : Fin m → Polynomial F} (hf_inj : Function.Injective f)
    (hf : ∀ s, (f s).Monic ∧ Irreducible (f s)) (lam : Fin m → {μ : YoungDiagram // μ ≠ ⊥})
    (N : Submodule F[X] (∀ s : Fin m, PrimaryModule F (f s) (lam s).1)) :
    N = Submodule.pi Set.univ (fun s ↦ N.map (LinearMap.proj s)) := by
  let E : ℕ := ∑ t : Fin m, (lam t).1.rowLen 0
  have hleE : ∀ t : Fin m, (lam t).1.rowLen 0 ≤ E := fun t ↦
    Finset.single_le_sum (f := fun s : Fin m ↦ (lam s).1.rowLen 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)
  have hkill : ∀ (t : Fin m) (y : PrimaryModule F (f t) (lam t).1), f t ^ E • y = 0 := fun t y ↦ by
    rw [← Nat.sub_add_cancel (hleE t), pow_add, mul_smul, PrimaryModule.smul_pow_rowLen_eq_zero,
      smul_zero]
  have hproj_mem : ∀ (s : Fin m) (x : ∀ t : Fin m, PrimaryModule F (f t) (lam t).1),
      x ∈ N → Pi.single s (x s) ∈ N := fun s x hx ↦ by
    have hcop : IsCoprime (f s ^ E) (∏ t ∈ Finset.univ.erase s, f t ^ E) :=
      IsCoprime.prod_right fun t ht ↦ by
        have hne : f s ≠ f t := fun h ↦ (Finset.ne_of_mem_erase ht).symm (hf_inj h)
        have hcop_st : IsCoprime (f s) (f t) :=
          (hf s).2.coprime_iff_not_dvd.mpr fun hdvd ↦ hne <| by
            obtain ⟨c, hc⟩ := hdvd
            have hcu : IsUnit c := ((hf t).2.isUnit_or_isUnit hc).resolve_left (hf s).2.not_isUnit
            exact Polynomial.eq_of_monic_of_associated (hf s).1 (hf t).1 ⟨hcu.unit, hc.symm⟩
        exact (hcop_st.pow_left (m := E)).pow_right (n := E)
    obtain ⟨a, b, hab⟩ := hcop
    let p : Polynomial F := b * ∏ t ∈ Finset.univ.erase s, f t ^ E
    have hpx : p • x = Pi.single s (x s) := funext fun t ↦ by
      by_cases hts : t = s
      · subst hts
        have hp_eq : p = 1 - a * f t ^ E := eq_sub_of_add_eq' hab
        rw [Pi.smul_apply, Pi.single_eq_same, hp_eq, sub_smul, one_smul, mul_smul, hkill t (x t),
          smul_zero, sub_zero]
      · rw [Pi.smul_apply, Pi.single_eq_of_ne hts]
        have hdvd : f t ^ E ∣ p := dvd_mul_of_dvd_right
          (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hts, Finset.mem_univ _⟩)) _
        obtain ⟨q, hq⟩ := hdvd
        rw [hq, mul_comm, mul_smul, hkill t (x t), smul_zero]
    rw [← hpx]; exact N.smul_mem p hx
  apply le_antisymm
  · intro x hx s _; exact ⟨x, hx, rfl⟩
  · intro x hx
    have hdecomp : x = ∑ s : Fin m, Pi.single s (x s) := funext fun t ↦ by
      rw [Finset.sum_apply, Finset.sum_eq_single t]
      · simp
      · intro s _ hst; exact Pi.single_eq_of_ne hst.symm _
      · intro ht; exact (ht (Finset.mem_univ t)).elim
    rw [hdecomp]
    refine Submodule.sum_mem N fun s _ ↦ ?_
    obtain ⟨y, hy, hys⟩ := hx s trivial
    rw [← hys]; exact hproj_mem s y hy

private noncomputable def piSubmoduleEquiv {m : ℕ} {f : Fin m → Polynomial F}
    (hf_inj : Function.Injective f) (hf : ∀ s, (f s).Monic ∧ Irreducible (f s))
    (lam : Fin m → {μ : YoungDiagram // μ ≠ ⊥}) :
    Submodule F[X] (∀ s : Fin m, PrimaryModule F (f s) (lam s).1) ≃
      ∀ s : Fin m, Submodule F[X] (PrimaryModule F (f s) (lam s).1) where
  toFun N s := N.map (LinearMap.proj s)
  invFun N := Submodule.pi Set.univ N
  left_inv N := (pi_submodule_eq_pi hf_inj hf lam N).symm
  right_inv N := funext fun s ↦ le_antisymm
    (by rintro _ ⟨x, hx, rfl⟩; exact hx s trivial)
    (fun y hy ↦ ⟨Pi.single s y, fun t _ ↦ by
      by_cases hts : t = s
      · subst hts; simpa using hy
      · simp [Pi.single_eq_of_ne hts], by simp⟩)

private noncomputable def submodulePiEquiv {m : ℕ} {M : Fin m → Type*}
    [∀ s, AddCommGroup (M s)] [∀ s, Module F[X] (M s)]
    (N : ∀ s : Fin m, Submodule F[X] (M s)) :
    (Submodule.pi Set.univ N : Submodule F[X] (∀ s, M s)) ≃ₗ[F[X]] ∀ s : Fin m, N s where
  toFun x s := ⟨x.1 s, x.2 s trivial⟩
  invFun y := ⟨fun s ↦ (y s).1, fun s _ ↦ (y s).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def dropBotPrimaryEquiv {m k : ℕ} {f : Fin m → Polynomial F}
    {μ : Fin m → YoungDiagram} (g : Fin k → Fin m) (hg_inj : Function.Injective g)
    (hg_rng : ∀ s, μ s ≠ ⊥ ↔ s ∈ Set.range g) :
    (∀ s : Fin m, PrimaryModule F (f s) (μ s)) ≃ₗ[F[X]]
      ∀ j : Fin k, PrimaryModule F (f (g j)) (μ (g j)) := by
  classical
  refine
    { toFun := fun x j ↦ x (g j)
      invFun := fun y s ↦ if h : ∃ j, g j = s then h.choose_spec ▸ y h.choose else 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦ funext fun s ↦ ?_
      right_inv := fun y ↦ funext fun j ↦ ?_ }
  · by_cases h : ∃ j, g j = s
    · simp only [h, ↓reduceDIte]
      generalize h.choose = j, h.choose_spec = hj
      subst hj; rfl
    · simp only [h, ↓reduceDIte]
      have hbot : μ s = ⊥ := not_not.mp fun hne ↦ h ((hg_rng s).mp hne)
      have hcol : (μ s).colLen 0 = 0 := by
        rw [hbot, YoungDiagram.colLen, Nat.find_eq_zero]; exact YoungDiagram.notMem_bot (0, 0)
      ext ⟨k, hk⟩; omega
  · have h : ∃ j', g j' = g j := ⟨j, rfl⟩
    simp only [h, ↓reduceDIte]
    have hj : h.choose = j := hg_inj h.choose_spec
    generalize h.choose = j', h.choose_spec = hje at hj ⊢
    subst hj; rfl

/-- **Polynomiality of Invariant Flags**: over a finite field $F$ and a finite-dimensional vector
space $V$, for any endomorphism $\Delta \in \mathrm{End}_F(V)$ with similarity class type $\tau$
and any list of dimensions $\mathbf{d}$, the number of descending $\Delta$-invariant flags of
dimensions $\mathbf{d}$ equals `(invariantFlagPoly τ dims).eval (Fintype.card F)`. -/
theorem card_invariantFlags_eq_eval_invariantFlagPoly [Fintype F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (Δ : Module.End F V) {τ : SimilarityClassType} (hτ : HasSimilarityClassType Δ τ)
    (dims : List ℕ) :
    (Nat.card (invariantFlags Δ dims) : ℤ) =
      (invariantFlagPoly τ dims).eval (Fintype.card F : ℤ) := by
  induction dims generalizing V τ with
  | nil =>
    rw [invariantFlagPoly_nil, Polynomial.eval_one]
    have : Unique (invariantFlags Δ []) :=
      ⟨⟨⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i _ _ ↦ i.elim0⟩⟩,
       fun ⟨_, _⟩ ↦ Subtype.ext (funext fun i ↦ i.elim0)⟩
    simp
  | cons d ds ih =>
    obtain ⟨m, f, lam, hf_inj, hf, hτ_eq, ⟨e⟩⟩ := hτ
    let L : List (ℕ+ × {μ : YoungDiagram // μ ≠ ⊥}) :=
      List.ofFn fun s ↦ (⟨(f s).natDegree, (hf s).2.natDegree_pos⟩, lam s)
    have hL_len : L.length = m := List.length_ofFn
    have hL_get : ∀ i : Fin L.length,
        L.get i = (⟨(f (i.cast hL_len)).natDegree, (hf _).2.natDegree_pos⟩, lam (i.cast hL_len)) :=
      fun i ↦ by simp [L]; rfl
    rw [hτ_eq, invariantFlagPoly_ofList]
    let Head := {U : Submodule F V // U.map Δ ≤ U ∧ Module.finrank F U = d}
    let eFlag : invariantFlags Δ (d :: ds) ≃
        Σ U : Head, invariantFlags (Δ.restrict (Submodule.map_le_iff_le_comap.mp U.2.1)) ds :=
      { toFun := fun ⟨W, hW_inv, hW_dim, hW_anti⟩ ↦
          let U : Head := ⟨W 0, hW_inv 0, hW_dim 0⟩
          ⟨U, ⟨fun i ↦ (W i.succ).comap U.1.subtype,
            fun i ↦ by
              rintro ⟨v, hv⟩ ⟨⟨x, hxU⟩, hxW, hEq⟩
              have hEq' : Δ x = v := congrArg Subtype.val hEq
              change v ∈ W i.succ
              rw [← hEq']; exact hW_inv i.succ ⟨x, hxW, rfl⟩,
            fun i ↦ by
              have hle : W i.succ ≤ W 0 := hW_anti 0 i.succ (Fin.zero_le _)
              have hmap : ((W i.succ).comap U.1.subtype).map U.1.subtype = W i.succ := by
                rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hle]
              dsimp only
              rw [(Submodule.equivMapOfInjective U.1.subtype U.1.injective_subtype _).finrank_eq,
                hmap]
              exact hW_dim i.succ,
            fun i j hij ↦ Submodule.comap_mono (hW_anti i.succ j.succ
              (Fin.succ_le_succ_iff.mpr hij))⟩⟩
        invFun := fun ⟨U, ⟨W', hW'_inv, hW'_dim, hW'_anti⟩⟩ ↦
          ⟨Fin.cases U.1 fun i ↦ (W' i).map U.1.subtype,
            Fin.cases U.2.1 fun i ↦ by
              rintro _ ⟨_, ⟨⟨x, hxU⟩, hxW', rfl⟩, rfl⟩
              exact ⟨⟨Δ x, U.2.1 ⟨x, hxU, rfl⟩⟩, hW'_inv i ⟨⟨x, hxU⟩, hxW', rfl⟩, rfl⟩,
            Fin.cases U.2.2 fun i ↦ by
              change Module.finrank F ((W' i).map U.1.subtype) = ds.get i
              rw [← (Submodule.equivMapOfInjective U.1.subtype U.1.injective_subtype _).finrank_eq]
              exact hW'_dim i,
            fun i j ↦ Fin.cases
              (Fin.cases (fun _ ↦ le_rfl) (fun _ _ _ ⟨⟨_, hxU⟩, _, hEq⟩ ↦ hEq ▸ hxU) j)
              (fun i' ↦ Fin.cases (fun h ↦ (Nat.not_succ_le_zero _ h).elim)
                (fun j' h ↦ Submodule.map_mono (hW'_anti i' j' (Fin.succ_le_succ_iff.mp h))) j) i⟩
        left_inv := fun ⟨W, _, _, hW_anti⟩ ↦ Subtype.ext <| funext fun i ↦
          Fin.cases rfl (fun j ↦ by
            simp only [Fin.cases_succ, Submodule.map_comap_eq, Submodule.range_subtype]
            exact inf_eq_right.mpr (hW_anti 0 j.succ (Fin.zero_le _))) i
        right_inv := fun ⟨U, ⟨W', _, _, _⟩⟩ ↦ Sigma.ext rfl <| heq_of_eq <| Subtype.ext <|
          funext fun i ↦ by
            simp only [Fin.cases_succ]
            exact Submodule.comap_map_eq_of_injective U.1.injective_subtype (W' i) }
    have : _root_.Finite V := Module.finite_of_finite F
    have : _root_.Finite (Submodule F V) := _root_.Finite.of_injective
      (fun U : Submodule F V ↦ (U : Set V)) SetLike.coe_injective
    classical
    cases nonempty_fintype Head
    let toTuple (U : Head) : ∀ s : Fin m, Submodule F[X] (PrimaryModule F (f s) (lam s).1) :=
      piSubmoduleEquiv hf_inj hf lam
        ((Module.AEval.mapSubmodule F V Δ ⟨U.1, Submodule.map_le_iff_le_comap.mp U.2.1⟩).map
          e.toLinearMap)
    let toDiag (U : Head) : Fin L.length → YoungDiagram := fun i ↦
      (PrimaryModule.exists_unique_subdiagram_of_submodule (hf (i.cast hL_len)).2
        (lam (i.cast hL_len)).1 (toTuple U (i.cast hL_len))).choose
    have htoDiag_iso : ∀ (U : Head) (i : Fin L.length),
        Nonempty (toTuple U (i.cast hL_len) ≃ₗ[F[X]]
          PrimaryModule F (f (i.cast hL_len)) (toDiag U i)) := fun U i ↦
      (PrimaryModule.exists_unique_subdiagram_of_submodule (hf _).2 _ _).choose_spec.1
    have htoDiag_le : ∀ (U : Head) (i : Fin L.length), toDiag U i ≤ (L.get i).2.1 := fun U i ↦ by
      rw [hL_get i]
      obtain ⟨eN⟩ := htoDiag_iso U i
      exact PrimaryModule.le_of_injective (hf _).2
        ((toTuple U _).subtype.comp eN.symm.toLinearMap)
        ((toTuple U _).injective_subtype.comp eN.symm.injective)
    have hU_aeval : ∀ U : Head,
        Nonempty (Module.AEval F U.1 (Δ.restrict (Submodule.map_le_iff_le_comap.mp U.2.1)) ≃ₗ[F[X]]
          ∀ s : Fin m, PrimaryModule F (f s) (toDiag U (s.cast hL_len.symm))) := fun U ↦ by
      let hU_inv := Submodule.map_le_iff_le_comap.mp U.2.1
      let e1 := Module.AEval.restrict_equiv_mapSubmodule Δ U.1 hU_inv
      let e2 := e.submoduleMap (Module.AEval.mapSubmodule F V Δ ⟨U.1, hU_inv⟩)
      have hsplit : (Module.AEval.mapSubmodule F V Δ ⟨U.1, hU_inv⟩).map e.toLinearMap =
          Submodule.pi Set.univ (toTuple U) :=
        pi_submodule_eq_pi hf_inj hf lam _
      let e3 : ((Module.AEval.mapSubmodule F V Δ ⟨U.1, hU_inv⟩).map e.toLinearMap) ≃ₗ[F[X]]
          ∀ s : Fin m, toTuple U s :=
        (LinearEquiv.ofEq _ _ hsplit).trans (submodulePiEquiv (toTuple U))
      let e4 : (∀ s : Fin m, toTuple U s) ≃ₗ[F[X]]
          ∀ s : Fin m, PrimaryModule F (f s) (toDiag U (s.cast hL_len.symm)) :=
        LinearEquiv.piCongrRight fun s ↦ Classical.choice (htoDiag_iso U (s.cast hL_len.symm))
      exact ⟨e1.trans (e2.trans (e3.trans e4))⟩
    have hU_dim : ∀ U : Head, (∑ i : Fin L.length, ((L.get i).1 : ℕ) * (toDiag U i).card) = d :=
      fun U ↦ by
        obtain ⟨eU⟩ := hU_aeval U
        have hfd : ∀ s : Fin m,
            FiniteDimensional F (PrimaryModule F (f s) (toDiag U (s.cast hL_len.symm))) :=
          fun s ↦ PrimaryModule.finiteDimensional (hf s).2.ne_zero _
        have hfr : Module.finrank F U.1 =
            ∑ s : Fin m, (f s).natDegree * (toDiag U (s.cast hL_len.symm)).card := by
          rw [(Module.AEval.of F U.1
                (Δ.restrict (Submodule.map_le_iff_le_comap.mp U.2.1))).finrank_eq,
            (eU.restrictScalars F).finrank_eq, Module.finrank_pi_fintype]
          exact Finset.sum_congr rfl fun s _ ↦ PrimaryModule.finrank_eq (hf s).2.ne_zero _
        rw [← U.2.2, hfr]
        exact Fintype.sum_equiv (finCongr hL_len) _ _ fun i ↦ by
          rw [hL_get i]; rfl
    have hU_type : ∀ U : Head,
        HasSimilarityClassType (Δ.restrict (Submodule.map_le_iff_le_comap.mp U.2.1))
          (Multiset.ofList (filterNonBot L (toDiag U))) := fun U ↦ by
      let idx := (List.finRange L.length).filter (fun i ↦ decide (toDiag U i ≠ ⊥))
      have hidx_nodup : idx.Nodup := (List.nodup_finRange _).filter _
      let g : Fin idx.length → Fin m := fun j ↦ (idx.get j).cast hL_len
      have hg_inj : Function.Injective g :=
        (finCongr hL_len).injective.comp (List.nodup_iff_injective_get.mp hidx_nodup)
      have hg_rng : ∀ s : Fin m, toDiag U (s.cast hL_len.symm) ≠ ⊥ ↔ s ∈ Set.range g := fun s ↦ by
        simp only [Set.mem_range, g]
        refine ⟨fun hne ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
        · have hmem : s.cast hL_len.symm ∈ idx := by simp [idx, hne]
          obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
          exact ⟨j, by rw [hj]; rfl⟩
        · have hne := of_decide_eq_true (List.mem_filter.mp (List.get_mem idx j)).2
          have hcast : s.cast hL_len.symm = idx.get j := by rw [← hj]; rfl
          rwa [hcast]
      let lam' : Fin idx.length → {μ : YoungDiagram // μ ≠ ⊥} := fun j ↦
        ⟨toDiag U (idx.get j), of_decide_eq_true (List.mem_filter.mp (List.get_mem idx j)).2⟩
      obtain ⟨eU⟩ := hU_aeval U
      let eDrop := dropBotPrimaryEquiv (f := f) (μ := fun s ↦ toDiag U (s.cast hL_len.symm))
        g hg_inj hg_rng
      refine ⟨idx.length, fun j ↦ f (g j), lam', hf_inj.comp hg_inj, fun j ↦ hf (g j), ?_, ?_⟩
      · congr 1
        have hofFn_congr : ∀ (l₁ l₂ : List (Fin L.length)) (_ : l₁ = l₂)
            (h₁ : ∀ x ∈ l₁, toDiag U x ≠ ⊥) (h₂ : ∀ x ∈ l₂, toDiag U x ≠ ⊥),
            (List.ofFn fun j : Fin l₁.length ↦ ((L.get (l₁.get j)).1,
                (⟨toDiag U (l₁.get j), h₁ _ (List.get_mem _ j)⟩ : {μ : YoungDiagram // μ ≠ ⊥}))) =
              List.ofFn fun j : Fin l₂.length ↦ ((L.get (l₂.get j)).1,
                (⟨toDiag U (l₂.get j), h₂ _ (List.get_mem _ j)⟩ :
                  {μ : YoungDiagram // μ ≠ ⊥})) := by
          rintro _ _ rfl _ _; rfl
        let fm : Fin L.length → Option (ℕ+ × {μ : YoungDiagram // μ ≠ ⊥}) := fun i ↦
          @dite _ (toDiag U i ≠ ⊥) (Classical.propDecidable _)
            (fun h ↦ some ((L.get i).1, ⟨toDiag U i, h⟩)) (fun _ ↦ none)
        have hfb : ∀ l : List (Fin L.length), l.filterMap fm =
            List.ofFn fun j : Fin (l.filter fun i ↦ decide (toDiag U i ≠ ⊥)).length ↦
              ((L.get ((l.filter fun i ↦ decide (toDiag U i ≠ ⊥)).get j)).1,
                (⟨toDiag U ((l.filter fun i ↦ decide (toDiag U i ≠ ⊥)).get j),
                  of_decide_eq_true (List.mem_filter.mp (List.get_mem _ j)).2⟩ :
                  {μ : YoungDiagram // μ ≠ ⊥})) := fun l ↦ by
          induction l with
          | nil => rfl
          | cons a as ihas =>
            by_cases ha : toDiag U a ≠ ⊥
            · have hf_eq : (a :: as).filter (fun i ↦ decide (toDiag U i ≠ ⊥)) =
                  a :: as.filter (fun i ↦ decide (toDiag U i ≠ ⊥)) := by simp [ha]
              have hm_eq : (a :: as).filterMap fm =
                  ((L.get a).1, ⟨toDiag U a, ha⟩) :: as.filterMap fm := by simp [fm, ha]
              rw [hm_eq, ihas]
              refine Eq.trans ?_ (hofFn_congr _ _ hf_eq.symm
                (fun x hx ↦ by
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact ha
                  · exact of_decide_eq_true (List.mem_filter.mp hx').2)
                (fun _ hx ↦ of_decide_eq_true (List.mem_filter.mp hx).2))
              rw [List.ofFn_succ]; rfl
            · have hf_eq : (a :: as).filter (fun i ↦ decide (toDiag U i ≠ ⊥)) =
                  as.filter (fun i ↦ decide (toDiag U i ≠ ⊥)) := by simp [ha]
              have hm_eq : (a :: as).filterMap fm = as.filterMap fm := by simp [fm, ha]
              rw [hm_eq, ihas]
              exact hofFn_congr _ _ hf_eq.symm
                (fun _ hx ↦ of_decide_eq_true (List.mem_filter.mp hx).2)
                (fun _ hx ↦ of_decide_eq_true (List.mem_filter.mp hx).2)
        rw [filterNonBot, show (List.finRange L.length).filterMap _ =
            (List.finRange L.length).filterMap fm from rfl, hfb (List.finRange L.length)]
        refine List.ext_getElem (by simp [idx]) fun n h₁ h₂ ↦ ?_
        simp only [List.getElem_ofFn, hL_get, lam', g, idx]
      · exact ⟨eU.trans eDrop⟩
    let Allowed := (Fintype.piFinset fun i : Fin L.length ↦ subDiagrams (L.get i).2.1).filter
      (fun μ ↦ (∑ i : Fin L.length, ((L.get i).1 : ℕ) * (μ i).card) = d)
    have hmaps : ∀ U ∈ (Finset.univ : Finset Head), toDiag U ∈ Allowed := fun U _ ↦
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ mem_subDiagrams.mpr (htoDiag_le U i),
        hU_dim U⟩
    have hcard_sigma : (Nat.card (invariantFlags Δ (d :: ds)) : ℤ) =
        ∑ U : Head, (invariantFlagPoly (Multiset.ofList (filterNonBot L (toDiag U))) ds).eval
          (Fintype.card F : ℤ) := by
      have hfin_flag : ∀ U : Head,
          _root_.Finite (invariantFlags (Δ.restrict (Submodule.map_le_iff_le_comap.mp U.2.1)) ds) :=
        fun U ↦ _root_.Finite.of_injective Subtype.val Subtype.val_injective
      rw [Nat.card_congr eFlag, Nat.card_sigma, Nat.cast_sum]
      exact Finset.sum_congr rfl fun U _ ↦ ih _ (hU_type U)
    rw [hcard_sigma, ← Finset.sum_fiberwise_of_maps_to hmaps]
    simp only [invariantFlagPolyList]
    change _ = Polynomial.evalRingHom (Fintype.card F : ℤ) _
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    change _ = Polynomial.eval (Fintype.card F : ℤ) _
    have hconst : ∑ U ∈ Finset.univ.filter (fun U : Head ↦ toDiag U = μ),
        (invariantFlagPoly (Multiset.ofList (filterNonBot L (toDiag U))) ds).eval
          (Fintype.card F : ℤ) =
        ((Finset.univ.filter (fun U : Head ↦ toDiag U = μ)).card : ℤ) *
          (invariantFlagPolyList (filterNonBot L μ) ds).eval (Fintype.card F : ℤ) := by
      rw [Finset.sum_congr rfl fun U hU ↦ by
            rw [(Finset.mem_filter.mp hU).2, invariantFlagPoly_ofList],
        Finset.sum_const, nsmul_eq_mul]
    rw [hconst, Polynomial.eval_mul, Polynomial.eval_prod]
    congr 1
    let fibMap : {U : Head // toDiag U = μ} →
        ∀ i : Fin L.length,
          {N : Submodule F[X] (PrimaryModule F (f (i.cast hL_len)) (lam (i.cast hL_len)).1) //
            Nonempty (N ≃ₗ[F[X]] PrimaryModule F (f (i.cast hL_len)) (μ i))} :=
      fun ⟨U, hU⟩ i ↦ ⟨toTuple U (i.cast hL_len), hU ▸ htoDiag_iso U i⟩
    have hfib_bij : Function.Bijective fibMap := by
      refine ⟨fun ⟨U₁, _⟩ ⟨U₂, _⟩ hEq ↦ Subtype.ext <| Subtype.ext ?_, fun N ↦ ?_⟩
      · have htup : toTuple U₁ = toTuple U₂ := funext fun s ↦ by
          have := congrArg Subtype.val (congrFun hEq (s.cast hL_len.symm))
          simpa [fibMap] using this
        have hmap := (piSubmoduleEquiv hf_inj hf lam).injective htup
        have hsub :
            Module.AEval.mapSubmodule F V Δ ⟨U₁.1, Submodule.map_le_iff_le_comap.mp U₁.2.1⟩ =
            Module.AEval.mapSubmodule F V Δ ⟨U₂.1, Submodule.map_le_iff_le_comap.mp U₂.2.1⟩ := by
          have := congrArg (Submodule.comap e.toLinearMap) hmap
          simpa [Submodule.comap_map_eq_of_injective e.injective] using this
        exact Subtype.mk.inj ((Module.AEval.mapSubmodule F V Δ).injective hsub)
      · let N' : ∀ s : Fin m, Submodule F[X] (PrimaryModule F (f s) (lam s).1) :=
          fun s ↦ (N (s.cast hL_len.symm)).1
        let M_ae : Submodule F[X] (Module.AEval F V Δ) :=
          (Submodule.pi Set.univ N').comap e.toLinearMap
        let U_inv := (Module.AEval.mapSubmodule F V Δ).symm M_ae
        have hU_inv_mem : ∀ x ∈ U_inv.1, Δ x ∈ U_inv.1 := fun x hx ↦ U_inv.2 hx
        have hU_map : (Module.AEval.mapSubmodule F V Δ U_inv).map e.toLinearMap =
            Submodule.pi Set.univ N' := by
          simp only [U_inv, OrderIso.apply_symm_apply, M_ae]
          exact Submodule.map_comap_eq_self (by rw [LinearEquiv.range]; exact le_top)
        have hU_dim' : Module.finrank F (U_inv : Submodule F V) = d := by
          have heU : Module.AEval F (U_inv : Submodule F V) (Δ.restrict hU_inv_mem) ≃ₗ[F[X]]
              ∀ s : Fin m, PrimaryModule F (f s) (μ (s.cast hL_len.symm)) :=
            (Module.AEval.restrict_equiv_mapSubmodule Δ U_inv.1 hU_inv_mem).trans <|
              (e.submoduleMap _).trans <| (LinearEquiv.ofEq _ _ hU_map).trans <|
                (submodulePiEquiv N').trans <|
                  LinearEquiv.piCongrRight fun s ↦ Classical.choice (N (s.cast hL_len.symm)).2
          have hfd : ∀ s : Fin m,
              FiniteDimensional F (PrimaryModule F (f s) (μ (s.cast hL_len.symm))) :=
            fun s ↦ PrimaryModule.finiteDimensional (hf s).2.ne_zero _
          rw [(Module.AEval.of F U_inv.1 (Δ.restrict hU_inv_mem)).finrank_eq,
            (heU.restrictScalars F).finrank_eq, Module.finrank_pi_fintype]
          simp_rw [PrimaryModule.finrank_eq (hf _).2.ne_zero]
          have hd := (Finset.mem_filter.mp hμ).2
          rw [← hd]
          exact (Fintype.sum_equiv (finCongr hL_len) _ _ fun i ↦ by rw [hL_get i]; rfl).symm
        let U : Head := ⟨U_inv.1, Submodule.map_le_iff_le_comap.mpr hU_inv_mem, hU_dim'⟩
        have hU_tup : toTuple U = N' := by
          simp only [toTuple, U, hU_map]
          exact (piSubmoduleEquiv hf_inj hf lam).apply_symm_apply N'
        have hU_diag : toDiag U = μ := funext fun i ↦ by
          have huniq := (PrimaryModule.exists_unique_subdiagram_of_submodule (hf (i.cast hL_len)).2
            (lam (i.cast hL_len)).1 (toTuple U (i.cast hL_len))).choose_spec.2
          exact (huniq (μ i) (by
            have hEq : toTuple U (i.cast hL_len) = (N i).1 := by rw [hU_tup]; simp [N']
            rw [hEq]; exact (N i).2)).symm
        exact ⟨⟨U, hU_diag⟩, funext fun i ↦ Subtype.ext (by
          change toTuple U (i.cast hL_len) = (N i).1
          rw [hU_tup]; simp [N'])⟩
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      Nat.card_congr (Equiv.ofBijective fibMap hfib_bij), Nat.card_pi, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [card_primarySubmod_eq_eval (hf (i.cast hL_len)).2, hL_get i, Polynomial.eval_comp,
      Polynomial.eval_pow, Polynomial.eval_X]
    rfl

end InvariantFlagPolynomiality

section ConcreteWitnesses

/-- Concrete witness over $\mathbb{F}_2^2$: the zero endomorphism has $3$ invariant $1$-dimensional
flags (lines in $\mathbb{F}_2^2$), matching `(invariantFlagPoly τ [1]).eval 2 = 3`. -/
theorem natCard_invariantFlags_zero_zmod_two_fin_two :
    Nat.card (invariantFlags (0 : Module.End (ZMod 2) (Fin 2 → ZMod 2)) [1]) = 3 := by
  let e : invariantFlags (0 : Module.End (ZMod 2) (Fin 2 → ZMod 2)) [1] ≃
      {b : Submodule (ZMod 2) (Fin 2 → ZMod 2) // Module.finrank (ZMod 2) b = 1} :=
    { toFun := fun ⟨W, _, hdim, _⟩ ↦ ⟨W 0, hdim 0⟩
      invFun := fun ⟨b, hb⟩ ↦ ⟨fun _ ↦ b, fun _ ↦ by simp, fun i ↦ by fin_cases i; exact hb,
        fun _ _ _ ↦ le_rfl⟩
      left_inv := fun ⟨W, _, _, _⟩ ↦ Subtype.ext <| funext fun i ↦ by fin_cases i; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr e, Submodule.natCard_finrank_eq (F := ZMod 2) (V := Fin 2 → ZMod 2) 1,
    Nat.card_zmod, Module.finrank_fin_fun]
  decide

/-- Concrete vanishing witness over $\mathbb{F}_2^2$: there are no invariant flags containing a
$3$-dimensional subspace of $\mathbb{F}_2^2$. -/
theorem natCard_invariantFlags_zero_zmod_two_fin_two_empty :
    Nat.card (invariantFlags (0 : Module.End (ZMod 2) (Fin 2 → ZMod 2)) [3]) = 0 := by
  have : IsEmpty (invariantFlags (0 : Module.End (ZMod 2) (Fin 2 → ZMod 2)) [3]) :=
    ⟨fun ⟨W, _, hdim, _⟩ ↦ by
      have hle : Module.finrank (ZMod 2) (W 0) ≤ Module.finrank (ZMod 2) (Fin 2 → ZMod 2) :=
        Submodule.finrank_le (W 0)
      have h3 : Module.finrank (ZMod 2) (W 0) = 3 := hdim 0
      rw [Module.finrank_fin_fun] at hle; omega⟩
  have : Fintype (invariantFlags (0 : Module.End (ZMod 2) (Fin 2 → ZMod 2)) [3]) :=
    Fintype.ofIsEmpty
  simp [Nat.card_eq_fintype_card]

end ConcreteWitnesses

end Module.End
