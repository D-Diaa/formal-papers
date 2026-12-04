module

public import PaperLib.Computability.EffectiveAlgebra.Linear.Dependence

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import TauCeti.Computability.RE

/-!
# Effective Steinitz Basis Theorem and Coordinate-Reduction Converse

Finite-matrix right-inverse characterization of linear independence over division rings,
the effective Steinitz greedy basis construction on `Denumerable` computable left vector spaces,
the converse coordinate-reduction theorem from a computable basis to a dependence algorithm,
and the resulting equivalence `Module.hasDependenceAlgorithm_iff_exists_isComputableBasis`.

## Main declarations

- Effective Steinitz basis: `Module.steinitzStage`, `Module.steinitzStage_def`,
  `Module.steinitzStage_zero`, `Module.steinitzStage_succ`, `Module.computable_steinitzStage`,
  `Module.steinitzBasis`, `Module.steinitzBasis_def`, `Module.mem_steinitzBasis_iff`,
  `Module.isComputableBasis_steinitzBasis`, `Module.exists_isComputableBasis`.
- Converse reduction & equivalence: `Module.IsComputableBasis.hasDependenceAlgorithm`,
  `Module.hasDependenceAlgorithm_iff_exists_isComputableBasis`.
-/

public section
open Encodable

/-! ### Private List Combinators and Finite-Matrix Right-Inverse Criterion -/

private lemma computable₂_zipWith {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    (dα : α) (dβ : β) {op : α → β → γ} (hop : Computable₂ op) :
    Computable₂ (List.zipWith op) := by
  have hmin : Computable fun p : List α × List β ↦ List.range (min p.1.length p.2.length) :=
    Primrec.list_range.to_comp.comp (Primrec.nat_min.to_comp.comp
      (Computable.list_length.comp Computable.fst) (Computable.list_length.comp Computable.snd))
  have hterm : Computable₂ fun (p : List α × List β) (i : ℕ) ↦
      op (p.1.getD i dα) (p.2.getD i dβ) :=
    Computable.to₂ <| hop.comp
      ((Primrec.list_getD dα).to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd)
      ((Primrec.list_getD dβ).to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
  refine Computable₂.mk <| (Computable.list_map hmin hterm).of_eq fun ⟨L₁, L₂⟩ ↦ ?_
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hiL₁ : i < L₁.length := by simp at hi₁; omega
  have hiL₂ : i < L₂.length := by simp at hi₁; omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL₁, List.getElem?_eq_getElem hiL₂]

private lemma primrecPred_list_nodup {α : Type*} [Primcodable α] :
    PrimrecPred (List.Nodup : List α → Prop) := by
  have henc : Primrec fun L : List α ↦ L.map encode :=
    Primrec.list_map Primrec.id (Primrec.encode.comp Primrec.snd).to₂
  have hmemNat : Primrec₂ fun (a : ℕ) (s : List ℕ) ↦ decide (a ∈ s) := by
    refine Primrec₂.mk <| (Primrec.list_foldr Primrec.snd (Primrec.const false)
      (Primrec.or.comp (Primrec.beq.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
      fun (p : ℕ × List ℕ) ↦ ?_
    rcases p with ⟨a, s⟩
    induction s with
    | nil => simp
    | cons b t ih => by_cases hab : a = b <;> simp [hab, List.foldr_cons, ← ih]
  let stepN : ℕ → Bool × List ℕ → Bool × List ℕ := fun x p ↦ (!decide (x ∈ p.2) && p.1, x :: p.2)
  have hndNat : Primrec fun s : List ℕ ↦ decide s.Nodup := by
    refine (Primrec.fst.comp (Primrec.list_foldr Primrec.id (Primrec.const (true, ([] : List ℕ)))
      ((Primrec.and.comp (Primrec.not.comp (hmemNat.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to₂)).of_eq fun s ↦ ?_
    suffices ∀ l : List ℕ, l.foldr stepN (true, []) = (decide l.Nodup, l) by
      dsimp only [id]; rw [this]
    intro l; induction l with
    | nil => simp
    | cons x t ih => rw [List.foldr_cons, ih]; simp [stepN, List.nodup_cons]
  exact (Primrec.eq.comp (hndNat.comp henc) (Primrec.const true)).of_eq fun L ↦ by
    simp [List.nodup_map_iff encode_injective]

private lemma zipWith_smul_sum_eq_fin_sum {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {C : List R} {L : List M} (h : C.length = L.length) :
    (List.zipWith (· • ·) C L).sum = ∑ i : Fin L.length, C.getD i.1 0 • L[i.1] := by
  induction C generalizing L with
  | nil => cases L with | nil => simp | cons _ _ => cases h
  | cons r cs ih =>
    cases L with
    | nil => cases h
    | cons v vs =>
      have h' : cs.length = vs.length := by simpa using h
      rw [List.zipWith_cons_cons, List.sum_cons, ih h']
      exact (Fin.sum_univ_succ fun i : Fin (vs.length + 1) ↦
        (r :: cs).getD i.1 0 • (v :: vs)[i.1]).symm

private lemma linearIndependent_pi_iff_exists_rightInverse {D : Type*} [DivisionRing D]
    {m N : ℕ} (A : Fin m → Fin N → D) : LinearIndependent D A ↔
      ∃ B : Fin N → Fin m → D, ∀ j k : Fin m,
        ∑ i : Fin N, A j i * B i k = if j = k then 1 else 0 := by
  classical
  refine ⟨fun hA ↦ ?_, fun ⟨B, hB⟩ ↦ Fintype.linearIndependent_iff.mpr fun c hc k ↦ ?_⟩
  · let W : Submodule D (Fin N → D) := Submodule.span D (Set.range A)
    let bW : Module.Basis (Fin m) D W := Module.Basis.span hA
    obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
    let Φ : Fin m → (Fin N → D) →ₗ[D] D := fun k ↦
      (Finsupp.lapply k).comp (bW.repr.toLinearMap.comp (W.projectionOnto U hWU))
    refine ⟨fun i k ↦ Φ k (Pi.single i 1), fun j k ↦ ?_⟩
    have hsum : ∑ i : Fin N, A j i * Φ k (Pi.single i 1) = Φ k (A j) := by
      have hpi : A j = ∑ i : Fin N, A j i • Pi.single i (1 : D) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hpi, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [(Φ k).map_smul, smul_eq_mul]
    have hAj : A j = (bW j : Fin N → D) := congrArg Subtype.val (Module.Basis.span_apply hA j).symm
    rw [hsum, hAj]; dsimp only [Φ, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply]
    rw [W.projectionOnto_apply_left hWU (bW j), bW.repr_self, Finsupp.single_apply]
  · have hzero : ∀ i : Fin N, ∑ j : Fin m, c j * A j i = 0 := fun i ↦ by
      simpa [Finset.sum_apply] using congrFun hc i
    have hcalc : (0 : D) = ∑ j : Fin m, c j * (∑ i : Fin N, A j i * B i k) := by
      calc (0 : D) = ∑ i : Fin N, (∑ j : Fin m, c j * A j i) * B i k := by simp [hzero]
        _ = ∑ i : Fin N, ∑ j : Fin m, c j * (A j i * B i k) :=
              Finset.sum_congr rfl fun _ _ ↦ by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
        _ = ∑ j : Fin m, ∑ i : Fin N, c j * (A j i * B i k) := Finset.sum_comm
        _ = ∑ j : Fin m, c j * (∑ i : Fin N, A j i * B i k) :=
              Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    simpa [hB] using hcalc.symm

private def listMatMul {D : Type*} [Semiring D] (A MT : List (List D)) : List (List D) :=
  A.map fun row ↦ MT.map fun col ↦ (List.zipWith (· * ·) row col).sum

private def listIdMat (D : Type*) [Semiring D] (m : ℕ) : List (List D) :=
  (List.range m).map fun j ↦ (List.range m).map fun k ↦ if j = k then 1 else 0

private def hasRightInverseMat {D : Type*} [Semiring D] (m N : ℕ) (A MT : List (List D)) : Prop :=
  MT.length = m ∧ (∀ col ∈ MT, col.length = N) ∧ listMatMul A MT = listIdMat D m

private lemma computable₂_listMatMul {D : Type*} [Primcodable D] [Semiring D]
    [IsComputableSemiring D] :
    Computable₂ (listMatMul : List (List D) → List (List D) → List (List D)) := by
  have hdot : Computable₂ fun u v : List D ↦ (List.zipWith (· * ·) u v).sum :=
    Computable.to₂ <| Computable.list_sum
      ((computable₂_zipWith (0 : D) (0 : D) computable₂_mul).comp Computable.fst Computable.snd)
  have hrow : Computable₂ fun (MT : List (List D)) (row : List D) ↦
      MT.map fun col ↦ (List.zipWith (· * ·) row col).sum :=
    Computable.to₂ <| Computable.list_map Computable.fst
      (hdot.comp (Computable.snd.comp Computable.fst) Computable.snd).to₂
  exact Computable₂.mk <| (Computable.list_map Computable.fst
    (hrow.comp (Computable.snd.comp Computable.fst) Computable.snd).to₂).of_eq fun _ ↦ rfl

private lemma computable_listIdMat (D : Type*) [Primcodable D] [Semiring D] :
    Computable (listIdMat D) := by
  have hentry : Computable₂ fun j k : ℕ ↦ (if j = k then (1 : D) else 0) :=
    Computable₂.mk <|
      (Computable.cond (Primrec.eq.decide.to_comp.comp Computable.fst Computable.snd)
        (Computable.const (1 : D)) (Computable.const (0 : D))).of_eq fun ⟨j, k⟩ ↦ by
          by_cases h : j = k <;> simp [h]
  have hrow : Computable₂ fun (m j : ℕ) ↦ (List.range m).map fun k ↦ if j = k then (1 : D) else 0 :=
    Computable.to₂ <| Computable.list_map (Primrec.list_range.to_comp.comp Computable.fst)
      (hentry.comp (Computable.snd.comp Computable.fst) Computable.snd).to₂
  exact (Computable.list_map Primrec.list_range.to_comp
    (hrow.comp Computable.fst Computable.snd).to₂).of_eq fun _ ↦ rfl

private lemma computablePred_hasRightInverseMat {D α : Type*} [Primcodable D] [Semiring D]
    [IsComputableSemiring D] [Primcodable α] {mFn NFn : α → ℕ} (hm : Computable mFn)
    (hN : Computable NFn) {AFn : α → List (List D)} (hA : Computable AFn) :
    ComputablePred fun p : α × List (List D) ↦
      hasRightInverseMat (mFn p.1) (NFn p.1) (AFn p.1) p.2 :=
  ((Computable.list_length.comp Computable.snd).computablePred_eq (hm.comp Computable.fst)).and
    ((ComputablePred.forall_mem_list Computable.snd
      ((Computable.list_length.comp Computable.snd).computablePred_eq
        (hN.comp (Computable.fst.comp Computable.fst)))).and
      ((computable₂_listMatMul.comp (hA.comp Computable.fst) Computable.snd).computablePred_eq
        ((computable_listIdMat D).comp (hm.comp Computable.fst))))

private lemma exists_hasRightInverseMat_iff {D : Type*} [DivisionRing D] {m N : ℕ}
    {A : List (List D)} (hmA : A.length = m) (hNA : ∀ row ∈ A, row.length = N) :
    (∃ MT : List (List D), hasRightInverseMat m N A MT) ↔
      LinearIndependent D (fun (j : Fin m) (i : Fin N) ↦ (A.getD j.1 []).getD i.1 0) := by
  have hdot : ∀ {k : ℕ} (u v : List D), u.length = k → v.length = k →
      (List.zipWith (· * ·) u v).sum = ∑ i : Fin k, u.getD i.1 0 * v.getD i.1 0 := by
    rintro _ u v hu rfl
    have h1 : (List.zipWith (· • ·) u v).sum = ∑ i : Fin v.length, u.getD i.1 0 • v[i.1] :=
      @zipWith_smul_sum_eq_fin_sum D D _ _ _ u v hu
    exact h1.trans (Finset.sum_congr rfl fun i _ ↦ by
      simp [List.getD_eq_getElem?_getD, smul_eq_mul])
  rw [linearIndependent_pi_iff_exists_rightInverse]
  refine ⟨fun ⟨MT, hMT_len, hMT_col, hmul⟩ ↦ ?_, fun ⟨B, hB⟩ ↦ ?_⟩
  · refine ⟨fun i k ↦ (MT.getD k.1 []).getD i.1 0, fun j k ↦ ?_⟩
    have hrow := congrArg (fun M ↦ (M.getD j.1 []).getD k.1 0) hmul
    have hjA : j.1 < A.length := hmA ▸ j.2
    have hkMT : k.1 < MT.length := hMT_len ▸ k.2
    simp only [listMatMul, listIdMat, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hjA, List.getElem?_eq_getElem hkMT, List.getElem?_range j.2,
      List.getElem?_range k.2, Option.map_some, Option.getD_some] at hrow
    have hsum := hdot A[j.1] MT[k.1] (hNA _ (List.getElem_mem _)) (hMT_col _ (List.getElem_mem _))
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjA,
      List.getElem?_eq_getElem hkMT, Option.getD_some] at hsum ⊢
    rw [← hsum]; simpa [Fin.ext_iff] using hrow
  · refine ⟨List.ofFn (fun k : Fin m ↦ List.ofFn (fun i : Fin N ↦ B i k)), List.length_ofFn,
      fun col hcol ↦ ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hcol; exact List.length_ofFn
    · refine List.ext_getElem (by simp [listMatMul, listIdMat, hmA]) fun j hj₁ hj₂ ↦ ?_
      have hj : j < m := by simpa [listIdMat] using hj₂
      refine List.ext_getElem (by simp [listMatMul, listIdMat]) fun k hk₁ hk₂ ↦ ?_
      have hk : k < m := by simpa [listIdMat] using hk₂
      simp only [listMatMul, listIdMat, List.getElem_map, List.getElem_ofFn, List.getElem_range]
      rw [hdot _ _ (hNA _ (List.getElem_mem _)) List.length_ofFn]
      have hjA : j < A.length := hmA ▸ hj
      have hcongr : (∑ i : Fin N, A[j].getD i.1 0 * (List.ofFn fun i' ↦ B i' ⟨k, hk⟩).getD i.1 0) =
          ∑ i : Fin N, (A.getD j []).getD i.1 0 * B i ⟨k, hk⟩ :=
        Finset.sum_congr rfl fun i _ ↦ by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjA]
      rw [hcongr]; simpa [Fin.ext_iff] using hB ⟨j, hj⟩ ⟨k, hk⟩

/-! ### Effective Steinitz Basis Theorem and Coordinate Converse -/

namespace Module

section Steinitz

/-- Stage `n` of the effective Steinitz greedy basis construction on `[Denumerable V]`. -/
noncomputable def steinitzStage (D V : Type*) [DivisionRing D] [Denumerable V] [AddCommGroup V]
    [Module D V] (n : ℕ) : List V :=
  ((List.range n).reverse.map (Denumerable.ofNat V)).independentSublist D

/-- Definitional unfolding of `Module.steinitzStage`. -/
theorem steinitzStage_def (D V : Type*) [DivisionRing D] [Denumerable V] [AddCommGroup V]
    [Module D V] (n : ℕ) : steinitzStage D V n =
      ((List.range n).reverse.map (Denumerable.ofNat V)).independentSublist D := by rfl

/-- Stage `0` of the Steinitz construction is the empty list. -/
@[simp, grind =] theorem steinitzStage_zero (D V : Type*) [DivisionRing D] [Denumerable V]
    [AddCommGroup V] [Module D V] : steinitzStage D V 0 = [] := by
  rw [steinitzStage_def]; simp

/-- Successor recursion equation for `Module.steinitzStage`: adjoin `Denumerable.ofNat V n` iff
doing so preserves `D`-linear independence. -/
@[simp, grind =] theorem steinitzStage_succ (D V : Type*) [DivisionRing D] [Denumerable V]
    [AddCommGroup V] [Module D V] (n : ℕ) : steinitzStage D V (n + 1) =
      let v := Denumerable.ofNat V n
      have := Classical.propDecidable ((v :: steinitzStage D V n).IsLinearDependent D)
      if (v :: steinitzStage D V n).IsLinearDependent D then steinitzStage D V n
      else v :: steinitzStage D V n := by
  rw [steinitzStage_def, steinitzStage_def, List.range_succ, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.map_cons, List.independentSublist_cons]

/-- `Module.steinitzStage D V` is computable when `[HasDependenceAlgorithm D V]`. -/
theorem computable_steinitzStage (D V : Type*) [Primcodable D] [DivisionRing D] [Denumerable V]
    [AddCommGroup V] [Module D V] [HasDependenceAlgorithm D V] :
    Computable (steinitzStage D V) :=
  (List.computable_independentSublist D V).comp
    (Primrec.list_map (Primrec.list_reverse.comp Primrec.list_range)
      ((Primrec.ofNat V).comp Primrec.snd).to₂).to_comp

private lemma encode_lt_of_mem_steinitzStage {D V : Type*} [DivisionRing D] [Denumerable V]
    [AddCommGroup V] [Module D V] {n : ℕ} {u : V} (hu : u ∈ steinitzStage D V n) :
    encode u < n := by
  have hmem := (List.sublist_independentSublist _).subset hu
  simp only [List.mem_map, List.mem_reverse, List.mem_range] at hmem
  obtain ⟨i, hi, rfl⟩ := hmem; rwa [Denumerable.encode_ofNat]

private lemma sublist_steinitzStage_of_le {D V : Type*} [DivisionRing D] [Denumerable V]
    [AddCommGroup V] [Module D V] {m n : ℕ} (hmn : m ≤ n) :
    (steinitzStage D V m).Sublist (steinitzStage D V n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction k with
  | zero => exact List.Sublist.refl _
  | succ k ih =>
    rw [Nat.add_succ, steinitzStage_succ]; dsimp only; split_ifs
    · exact ih
    · exact ih.cons _

/-- Canonical effective Steinitz basis `B = ⋃ₙ {u | u ∈ steinitzStage D V n}` of a `Denumerable`
vector space `V` over `D`. -/
def steinitzBasis (D V : Type*) [DivisionRing D] [Denumerable V] [AddCommGroup V] [Module D V] :
    Set V := {u : V | ∃ n : ℕ, u ∈ steinitzStage D V n}

/-- Definitional unfolding of `Module.steinitzBasis`. -/
theorem steinitzBasis_def (D V : Type*) [DivisionRing D] [Denumerable V] [AddCommGroup V]
    [Module D V] : steinitzBasis D V = {u : V | ∃ n : ℕ, u ∈ steinitzStage D V n} := by rfl

/-- Exact stage-`encode v` decision criterion for membership in `Module.steinitzBasis D V`. -/
theorem mem_steinitzBasis_iff {D V : Type*} [DivisionRing D] [Denumerable V] [AddCommGroup V]
    [Module D V] {v : V} :
    v ∈ steinitzBasis D V ↔ ¬ (v :: steinitzStage D V (encode v)).IsLinearDependent D := by
  classical
  refine ⟨fun ⟨m, hm⟩ hdep ↦ ?_, fun hndep ↦ ⟨encode v + 1, ?_⟩⟩
  · have hlt : encode v < m := encode_lt_of_mem_steinitzStage hm
    have hstay : ∀ k : ℕ, v ∈ steinitzStage D V (encode v + 1 + k) →
        v ∈ steinitzStage D V (encode v + 1) := fun k hk ↦ by
      induction k with
      | zero => exact hk
      | succ k ih =>
        rw [Nat.add_succ, steinitzStage_succ] at hk; dsimp only at hk; split_ifs at hk
        · exact ih hk
        · rcases List.mem_cons.mp hk with heq | hmem
          · have hc := congrArg encode heq; rw [Denumerable.encode_ofNat] at hc; omega
          · exact ih hmem
    have hm1 := hstay (m - (encode v + 1))
      (by rwa [show encode v + 1 + (m - (encode v + 1)) = m by omega])
    rw [steinitzStage_succ] at hm1; dsimp only at hm1
    simp only [Denumerable.ofNat_encode, hdep, ↓reduceIte] at hm1
    exact Nat.lt_irrefl _ (encode_lt_of_mem_steinitzStage hm1)
  · rw [steinitzStage_succ]; dsimp only
    simp only [Denumerable.ofNat_encode, hndep, ↓reduceIte]
    exact List.mem_cons_self

/-- **Effective Steinitz Basis Theorem**: every `Denumerable` computable left `D`-vector space `V`
over a computable division ring `D` with `[HasDependenceAlgorithm D V]` has `steinitzBasis D V` as a
computable `D`-linear basis. -/
theorem isComputableBasis_steinitzBasis (D V : Type*) [Primcodable D] [DivisionRing D]
    [Denumerable V] [AddCommGroup V] [Module D V] [HasDependenceAlgorithm D V] :
    IsComputableBasis D V (steinitzBasis D V) := by
  rw [isComputableBasis_iff_forall_nodup_list]
  refine ⟨?_, ?_, fun L hnd hLB ↦ ?_⟩
  · exact (ComputablePred.computable_of_manyOneReducible
      (ManyOneReducible.mk _ (Computable.list_cons.comp Computable.id
        ((computable_steinitzStage D V).comp Primrec.encode.to_comp)))
      (computablePred_isLinearDependent D V).not).of_eq fun _ ↦ mem_steinitzBasis_iff.symm
  · rw [eq_top_iff]; intro v _
    have hmem_raw : v ∈ {u : V |
        u ∈ (List.range (encode v + 1)).reverse.map (Denumerable.ofNat V)} := by
      simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_reverse, List.mem_range]
      exact ⟨encode v, Nat.lt_succ_self _, Denumerable.ofNat_encode v⟩
    have hsp : v ∈ Submodule.span D {u | u ∈ steinitzStage D V (encode v + 1)} := by
      rw [steinitzStage_def, List.span_independentSublist]; exact Submodule.subset_span hmem_raw
    have hsub_st : {u : V | u ∈ steinitzStage D V (encode v + 1)} ⊆ steinitzBasis D V :=
      fun _ hu ↦ ⟨encode v + 1, hu⟩
    exact Submodule.span_mono hsub_st hsp
  · classical
    let N : ℕ := (L.map encode).foldr max 0 + 1
    have hle_max : ∀ a (s : List ℕ), a ∈ s → a ≤ s.foldr max 0 := fun a s hs ↦ by
      induction s with
      | nil => cases hs
      | cons b t ih =>
        rw [List.foldr_cons]
        exact (List.mem_cons.mp hs).elim (fun h ↦ h ▸ le_max_left _ _)
          fun h ↦ (ih h).trans (le_max_right _ _)
    have hsubN : ∀ u ∈ L, u ∈ steinitzStage D V N := fun u hu ↦ by
      have hu1 : u ∈ steinitzStage D V (encode u + 1) := by
        have hndep := mem_steinitzBasis_iff.mp (hLB u hu)
        rw [steinitzStage_succ]; dsimp only
        simp only [Denumerable.ofNat_encode, hndep, ↓reduceIte]
        exact List.mem_cons_self
      exact (sublist_steinitzStage_of_le
        (Nat.succ_le_succ (hle_max (encode u) _ (List.mem_map_of_mem hu)))).subset hu1
    let BN := steinitzStage D V N
    have hBN : BN.IsLinearIndependent D := List.isLinearIndependent_independentSublist _
    let idx : Fin L.length → Fin BN.length := fun i ↦
      ⟨BN.idxOf L[i], List.idxOf_lt_length_of_mem (hsubN L[i] (List.getElem_mem _))⟩
    have hget : ∀ i : Fin L.length, BN[idx i] = L[i] := fun _ ↦ List.getElem_idxOf _
    have hinj : Function.Injective idx := fun _ _ hij ↦
      List.nodup_iff_injective_get.mp hnd (by simpa [hget] using congrArg (BN[·]) hij)
    rw [List.isLinearIndependent_def]
    convert (List.isLinearIndependent_def D BN |>.mp hBN).comp idx hinj using 1
    ext i; exact (hget i).symm

/-- Existential form of `Module.isComputableBasis_steinitzBasis`. -/
theorem exists_isComputableBasis (D V : Type*) [Primcodable D] [DivisionRing D] [Denumerable V]
    [AddCommGroup V] [Module D V] [HasDependenceAlgorithm D V] :
    ∃ B : Set V, IsComputableBasis D V B :=
  ⟨steinitzBasis D V, isComputableBasis_steinitzBasis D V⟩

end Steinitz

/-- **Converse Reduction from a Computable Basis to a Dependence Algorithm**: any computable left
`D`-vector space `V` admitting a computable `D`-linear basis possesses a dependence algorithm. -/
theorem IsComputableBasis.hasDependenceAlgorithm {D V : Type*} [Primcodable D] [DivisionRing D]
    [Primcodable V] [AddCommGroup V] [Module D V] [IsComputableModule D V] {B : Set V}
    (hB : IsComputableBasis D V B) : HasDependenceAlgorithm D V := by
  have _ : IsComputableSemiring D := IsComputableModule.isComputableSemiring D V
  have _ : IsComputableAddMonoid V := IsComputableModule.isComputableAddMonoid D V
  have hB' := isComputableBasis_iff.mp hB
  rw [hasDependenceAlgorithm_iff_rePred_isLinearIndependent]
  let evalMat : List (List D) → List V → List V := fun C E ↦
    C.map fun row ↦ (List.zipWith (· • ·) row E).sum
  have hevalMat : Computable₂ evalMat := Computable₂.mk <| (Computable.list_map Computable.fst
    (Computable.list_sum ((computable₂_zipWith (0 : D) (0 : V) computable₂_smul).comp
      Computable.snd (Computable.snd.comp Computable.fst))).to₂).of_eq fun _ ↦ rfl
  have hE := Computable.fst.comp (Computable.fst.comp
    (Computable.snd (α := List V) (β := (List V × List (List D)) × List (List D))))
  have hC := Computable.snd.comp (Computable.fst.comp
    (Computable.snd (α := List V) (β := (List V × List (List D)) × List (List D))))
  have hnd := ComputablePred.computable_of_manyOneReducible
    (ManyOneReducible.mk _ hE) primrecPred_list_nodup.computablePred
  have heB := ComputablePred.forall_mem_list hE
    (ComputablePred.computable_of_manyOneReducible (ManyOneReducible.mk _ Computable.snd) hB'.1)
  have hCl := (Computable.list_length.comp hC).computablePred_eq
    (Computable.list_length.comp Computable.fst)
  have hCr := ComputablePred.forall_mem_list hC ((Computable.list_length.comp
    Computable.snd).computablePred_eq (Computable.list_length.comp (hE.comp Computable.fst)))
  have hev := (hevalMat.comp hC hE).computablePred_eq Computable.fst
  have hri : ComputablePred fun p : (List V × (List V × List (List D))) × List (List D) ↦
      hasRightInverseMat p.1.1.length p.1.2.1.length p.1.2.2 p.2 :=
    computablePred_hasRightInverseMat (Computable.list_length.comp Computable.fst)
      (Computable.list_length.comp (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
  have hri' := ComputablePred.computable_of_manyOneReducible
    (ManyOneReducible.mk _ ((Computable.fst.pair (Computable.fst.comp Computable.snd)).pair
      (Computable.snd.comp Computable.snd))) hri
  refine (PaperLib.REPred.exists_primcodable
    (hnd.and (heB.and (hCl.and (hCr.and (hev.and hri'))))).to_re).of_eq fun L ↦ ⟨?_, fun hL ↦ ?_⟩
  · rintro ⟨⟨⟨E, C⟩, MT⟩, hEnd, hEB, hCl', hCr', hev', hMT⟩
    dsimp only at hEnd hEB hCl' hCr' hev' hMT
    have hEli : E.IsLinearIndependent D :=
      (isComputableBasis_iff_forall_nodup_list.mp hB).2.2 E hEnd hEB
    have hA_li := (exists_hasRightInverseMat_iff hCl' hCr').mp ⟨MT, hMT⟩
    rw [List.isLinearIndependent_def]
    refine Fintype.linearIndependent_iff.mpr fun g hg k ↦ ?_
    have hcomb : ∀ j : Fin L.length,
        ∑ i : Fin E.length, ((C.getD j.1 []).getD i.1 0) • E[i.1] = L[j] := fun j ↦ by
      have hj := congrArg (fun s : List V ↦ s[j.1]?) hev'
      have hjC : j.1 < C.length := by omega
      have hrow_len : C[j.1].length = E.length := hCr' _ (List.getElem_mem _)
      simp only [evalMat, List.getElem?_map, List.getElem?_eq_getElem hjC,
        List.getElem?_eq_getElem j.2, Option.map_some, Option.some.injEq] at hj
      rw [zipWith_smul_sum_eq_fin_sum hrow_len] at hj
      refine Eq.trans ?_ hj
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjC]
    have hE_rel : ∑ i : Fin E.length,
        (∑ j : Fin L.length, g j * (C.getD j.1 []).getD i.1 0) • E[i.1] = 0 := by
      calc ∑ i : Fin E.length,
          (∑ j : Fin L.length, g j * (C.getD j.1 []).getD i.1 0) • E[i.1]
          = ∑ j : Fin L.length, g j •
              ∑ i : Fin E.length, ((C.getD j.1 []).getD i.1 0) • E[i.1] := by
            simp_rw [Finset.sum_smul, mul_smul, Finset.smul_sum]; exact Finset.sum_comm
        _ = ∑ j : Fin L.length, g j • L[j] := Finset.sum_congr rfl fun j _ ↦ by rw [hcomb j]
        _ = 0 := hg
    have hcoeff0 := Fintype.linearIndependent_iff.mp
      ((List.isLinearIndependent_def D E).mp hEli) _ hE_rel
    exact Fintype.linearIndependent_iff.mp hA_li g
      (funext fun i ↦ by simpa [Finset.sum_apply] using hcoeff0 i) k
  · classical
    have hmemB : ∀ j : Fin L.length, ∃ s : Finset V, ↑s ⊆ B ∧ L[j] ∈ Submodule.span D (s : Set V) :=
      fun _ ↦ Submodule.mem_span_finite_of_mem_span (by rw [hB'.2.1]; trivial)
    let S : Finset V := Finset.univ.biUnion fun j : Fin L.length ↦ (hmemB j).choose
    let E : List V := S.toList
    have hEnd : E.Nodup := S.nodup_toList
    have hEB : ∀ e ∈ E, e ∈ B := fun e he ↦ by
      obtain ⟨j, -, hej⟩ := Finset.mem_biUnion.mp (Finset.mem_toList.mp he)
      exact (hmemB j).choose_spec.1 hej
    have hLE : ∀ j : Fin L.length, ∃ cs : List D, cs.length = E.length ∧
        (List.zipWith (· • ·) cs E).sum = L[j] := fun j ↦ by
      rw [← List.mem_span_setOf_mem_iff_exists_list]
      refine Submodule.span_mono (fun u hu ↦ ?_) (hmemB j).choose_spec.2
      exact Finset.mem_toList.mpr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hu⟩)
    let C : List (List D) := List.ofFn fun j : Fin L.length ↦ (hLE j).choose
    have hCl : C.length = L.length := List.length_ofFn
    have hCr : ∀ row ∈ C, row.length = E.length := fun row hrow ↦ by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow; exact (hLE j).choose_spec.1
    have hev : evalMat C E = L := List.ext_getElem (by simp [evalMat, hCl]) fun j hj₁ hj₂ ↦ by
      simp [evalMat, C, (hLE ⟨j, hj₂⟩).choose_spec.2]
    have hA_li : LinearIndependent D
        (fun (j : Fin L.length) (i : Fin E.length) ↦ (C.getD j.1 []).getD i.1 0) := by
      refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
      have hrel : ∑ j : Fin L.length, g j • L[j] = 0 := by
        have hcomb : ∀ j : Fin L.length,
            L[j] = ∑ i : Fin E.length, ((C.getD j.1 []).getD i.1 0) • E[i.1] := fun j ↦ by
          have h1 := (hLE j).choose_spec.2.symm
          rw [zipWith_smul_sum_eq_fin_sum (hLE j).choose_spec.1] at h1
          exact h1.trans (Finset.sum_congr rfl fun i _ ↦ by
            simp [C, List.getD_eq_getElem?_getD, j.2])
        calc ∑ j : Fin L.length, g j • L[j]
            = ∑ i : Fin E.length,
                (∑ j : Fin L.length, g j * (C.getD j.1 []).getD i.1 0) • E[i.1] := by
              conv_lhs => arg 2; ext j; rw [hcomb j]
              simp_rw [Finset.smul_sum, smul_smul]
              exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_smul).symm)
          _ = 0 := Finset.sum_eq_zero fun i _ ↦ by
              have hi0 : ∑ j : Fin L.length, g j * (C.getD j.1 []).getD i.1 0 = 0 := by
                simpa [Finset.sum_apply] using congrFun hg i
              rw [hi0, zero_smul]
      exact Fintype.linearIndependent_iff.mp ((List.isLinearIndependent_def D L).mp hL) g hrel
    obtain ⟨MT, hMT⟩ := (exists_hasRightInverseMat_iff hCl hCr).mpr hA_li
    exact ⟨((E, C), MT), hEnd, hEB, hCl, hCr, hev, hMT⟩

/-- On any `Denumerable` computable left `D`-vector space `V` over a computable division ring `D`,
`HasDependenceAlgorithm D V` holds if and only if `V` admits a computable `D`-linear basis. -/
theorem hasDependenceAlgorithm_iff_exists_isComputableBasis (D V : Type*) [Primcodable D]
    [DivisionRing D] [Denumerable V] [AddCommGroup V] [Module D V] [IsComputableModule D V] :
    HasDependenceAlgorithm D V ↔ ∃ B : Set V, IsComputableBasis D V B :=
  ⟨fun _ ↦ exists_isComputableBasis D V, fun ⟨_, hB⟩ ↦ hB.hasDependenceAlgorithm⟩

end Module
end
