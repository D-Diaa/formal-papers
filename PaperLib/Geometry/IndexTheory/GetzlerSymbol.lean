module

public import PaperLib.Geometry.IndexTheory.NormalLaplacian
public import PaperLib.Geometry.IndexTheory.MehlerKernel
public import PaperLib.Geometry.IndexTheory.CharacteristicForm
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Smooth Getzler Symbol Calculus

This file builds the right-Clifford symbol extraction map `cliffordRightPart`, the polynomial
symbol readout `polySymbol`, and the smooth Getzler rescaling predicate `HasGetzlerSymbol` on
normal balls `getzlerDom b r₁`.

## Main definitions

- `TauCeti.extCoord`, `TauCeti.cliffordRightPart`, `TauCeti.matToCLM`, `TauCeti.polySymbol`.
- `TauCeti.coordVec`, `TauCeti.getzlerDom`, `TauCeti.HasGetzlerSymbol`.

## Main results

- `TauCeti.trace_signatureChirality_eq_trace_cliffordRightPart`: Berezin supertrace identity.
- `TauCeti.polySymbol_covDerivOp`, `TauCeti.polySymbol_cliffQuadMat_mul`: algebraic action of
  `covDerivOp` and `cliffQuadMat` on polynomial symbols.
- Closure lemmas for `HasGetzlerSymbol` under sums, scalar multipliers, `cliffL`, `cliffR`,
  Hadamard factorization (`exists_hadamard_getzlerDom`), and frame derivatives
  (`hasGetzlerSymbol_fderiv_frame`).
- `TauCeti.hasGetzlerSymbol_cliffordRightPart_univ_zero_of_lt` and
  `TauCeti.hasGetzlerSymbol_cliffordRightPart_univ_zero_of_eq`: top-degree evaluation at `x = 0`.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix
open Bundle Finset Filter Topology MeasureTheory Module

noncomputable section

public section

namespace TauCeti

open PaperLib

/-! ### 1. Right-Clifford symbol extraction and polynomial symbol map -/

section CliffordRightSymbol

/-- Sign `(-1)^{|{j ∈ I | j < i}|}` appearing when inserting or erasing `i` in a sorted
exterior or Clifford monomial. -/
def signLt {n : ℕ} (i : Fin n) (I : Finset (Fin n)) : ℝ :=
  (-1 : ℝ) ^ (I.filter (· < i)).card

theorem signLt_def {n : ℕ} (i : Fin n) (I : Finset (Fin n)) :
    signLt i I = (-1 : ℝ) ^ (I.filter (· < i)).card := by rfl

private lemma signLt_erase {n : ℕ} (i : Fin n) (I : Finset (Fin n)) :
    signLt i (I.erase i) = signLt i I := by
  simp only [signLt_def]
  congr 2
  ext j
  simp only [mem_filter, mem_erase]
  exact ⟨fun ⟨⟨_, hj⟩, hlt⟩ ↦ ⟨hj, hlt⟩,
    fun ⟨hj, hlt⟩ ↦ ⟨⟨ne_of_lt hlt, hj⟩, hlt⟩⟩

private lemma signLt_insert {n : ℕ} (i : Fin n) (I : Finset (Fin n)) :
    signLt i (insert i I) = signLt i I := by
  simp only [signLt_def]
  congr 2
  ext j
  simp only [mem_filter, mem_insert]
  exact ⟨fun ⟨h, hlt⟩ ↦ ⟨h.resolve_left (ne_of_lt hlt), hlt⟩,
    fun ⟨hj, hlt⟩ ↦ ⟨Or.inr hj, hlt⟩⟩

/-- Coordinate readout along the basis monomial `(Pi.basisFun ℝ (Fin n)).ExteriorAlgebra I`. -/
def extCoord (n : ℕ) (I : Finset (Fin n)) : ExteriorAlgebra ℝ (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  (Pi.basisFun ℝ (Fin n)).ExteriorAlgebra.coord I

theorem extCoord_def (n : ℕ) (I : Finset (Fin n)) :
    extCoord n I = (Pi.basisFun ℝ (Fin n)).ExteriorAlgebra.coord I := by rfl

@[simp]
theorem extCoord_univ (n : ℕ) : extCoord n Finset.univ = topExteriorCoeff n := by
  rw [extCoord_def, topExteriorCoeff_def]

@[simp]
theorem extCoord_basis {n : ℕ} (I J : Finset (Fin n)) :
    extCoord n I ((Pi.basisFun ℝ (Fin n)).ExteriorAlgebra J) = if I = J then 1 else 0 := by
  simp only [extCoord_def, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  by_cases h : I = J <;> simp [h, eq_comm]

theorem extCoord_one {n : ℕ} (I : Finset (Fin n)) :
    extCoord n I (1 : ExteriorAlgebra ℝ (Fin n → ℝ)) = if I = ∅ then 1 else 0 := by
  have h1 : (1 : ExteriorAlgebra ℝ (Fin n → ℝ)) =
      (Pi.basisFun ℝ (Fin n)).ExteriorAlgebra ∅ := by
    rw [ExteriorAlgebra.basis_apply_ofCard (s_card := Finset.card_empty),
      ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_zero_apply]
  rw [h1, extCoord_basis]

private lemma sort_pairwise_lt {n : ℕ} (S : Finset (Fin n)) :
    (S.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2

private lemma extProd_eq_sort_prod {n : ℕ} (I : Finset (Fin n)) :
    (Pi.basisFun ℝ (Fin n)).ExteriorAlgebra I =
      ((I.sort (· ≤ ·)).map (extGen n)).prod := by
  rw [ExteriorAlgebra.basis_apply_ofCard (s_card := rfl), ExteriorAlgebra.ιMulti_family,
    ExteriorAlgebra.ιMulti_apply]
  let f : Fin I.card ↪o Fin n :=
    Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard (s := I) rfl)
  have hlist : List.ofFn f = I.sort (· ≤ ·) := by
    refine (sort_eq_of_perm_pairwise ?_ ?_).symm
    · refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr f.injective) I.nodup_toList).mpr ?_
      intro x
      have hmem := Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
        (Set.powersetCard.ofCard (s := I) rfl) x
      simpa [f, List.mem_ofFn, mem_toList, Set.mem_range, Set.powersetCard.ofCard] using hmem
    · exact List.pairwise_ofFn.mpr fun i j hij ↦ (f.strictMono hij).le
  have hmap : (List.ofFn fun i : Fin I.card ↦
      ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin n) (f i))) = (List.ofFn f).map (extGen n) := by
    rw [List.map_ofFn]
    congr 1; ext i; simp only [Function.comp_def, extGen_def, Pi.basisFun_apply]
  simpa [f, hlist] using congrArg List.prod hmap

private lemma gen_mul_list_prod {n : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    (g : Fin n → A) (c : ℝ)
    (hsq : ∀ i, g i * g i = c • (1 : A))
    (hanti : ∀ {i j}, i ≠ j → g i * g j = -(g j * g i))
    (i : Fin n) : ∀ (l : List (Fin n)), l.Pairwise (· < ·) →
      g i * (l.map g).prod =
        if i ∈ l then
          (c * (-1 : ℝ) ^ (l.filter (fun j ↦ decide (j < i))).length) •
            (((l.toFinset.erase i).sort (· ≤ ·)).map g).prod
        else
          ((-1 : ℝ) ^ (l.filter (fun j ↦ decide (j < i))).length) •
            (((insert i l.toFinset).sort (· ≤ ·)).map g).prod := by
  intro l
  induction l with
  | nil =>
    intro _
    simp only [List.not_mem_nil, ↓reduceIte, List.map_nil, List.prod_nil, mul_one,
      List.filter_nil, List.length_nil, pow_zero, one_smul, List.toFinset_nil,
      insert_empty_eq, sort_singleton, List.map_cons, List.prod_cons]
  | cons j t ih =>
    intro hpw
    rw [List.pairwise_cons] at hpw
    have hnd : (j :: t).Nodup :=
      List.pairwise_cons.mpr ⟨fun a ha ↦ ne_of_lt (hpw.1 a ha), hpw.2.imp fun h ↦ ne_of_lt h⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hi_not : i ∉ j :: t := by
        simp only [List.mem_cons, not_or]
        exact ⟨ne_of_lt hij, fun ht ↦ (lt_asymm hij (hpw.1 i ht))⟩
      have hflt : ((j :: t).filter (fun a ↦ decide (a < i))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        simp only [decide_eq_true_eq, not_lt]
        rcases List.mem_cons.mp ha with rfl | hat
        · exact hij.le
        · exact (hij.trans (hpw.1 a hat)).le
      have hsort : (insert i (j :: t).toFinset).sort (· ≤ ·) = i :: j :: t := by
        refine sort_eq_of_perm_pairwise ?_ ?_
        · refine (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨hi_not, hnd⟩)
            (Finset.nodup_toList _)).mpr ?_
          intro x; simp [mem_toList, List.mem_cons]
        · exact List.pairwise_cons.mpr
            ⟨fun a ha ↦ by
              rcases List.mem_cons.mp ha with rfl | hat
              · exact hij.le
              · exact (hij.trans (hpw.1 a hat)).le,
              (List.pairwise_cons.mpr hpw).imp fun h ↦ h.le⟩
      simp only [hi_not, ↓reduceIte, hflt, List.length_nil, pow_zero, one_smul, hsort,
        List.map_cons, List.prod_cons]
    · have hi_mem : i ∈ i :: t := List.mem_cons_self
      have hflt : ((i :: t).filter (fun a ↦ decide (a < i))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        simp only [decide_eq_true_eq, not_lt]
        rcases List.mem_cons.mp ha with rfl | hat
        · exact le_rfl
        · exact (hpw.1 a hat).le
      have hi_not_t : i ∉ t := fun ht ↦ (lt_irrefl i) (hpw.1 i ht)
      have hsort : ((i :: t).toFinset.erase i).sort (· ≤ ·) = t := by
        refine sort_eq_of_perm_pairwise ?_ (hpw.2.imp fun h ↦ h.le)
        refine (List.perm_ext_iff_of_nodup (List.nodup_cons.mp hnd).2
          (Finset.nodup_toList _)).mpr ?_
        intro x
        simp only [mem_toList, mem_erase, List.mem_toFinset, List.mem_cons]
        exact ⟨fun hx ↦ ⟨fun h ↦ hi_not_t (h ▸ hx), Or.inr hx⟩,
          fun ⟨hne, h⟩ ↦ h.resolve_left hne⟩
      simp only [hi_mem, ↓reduceIte, hflt, List.length_nil, pow_zero, mul_one, hsort,
        List.map_cons, List.prod_cons, ← mul_assoc, hsq, smul_mul_assoc, one_mul]
    · have hij_ne : i ≠ j := ne_of_gt hji
      have hflt : ((j :: t).filter (fun a ↦ decide (a < i))).length =
          (t.filter (fun a ↦ decide (a < i))).length + 1 := by
        simp [hji]
      have hih := ih hpw.2
      have hstep : g i * ((j :: t).map g).prod = -(g j * (g i * (t.map g).prod)) := by
        simp only [List.map_cons, List.prod_cons, ← mul_assoc, hanti hij_ne, neg_mul]
      rw [hstep, hih]
      by_cases hit : i ∈ t
      · have hi_mem : i ∈ j :: t := List.mem_cons_of_mem j hit
        have hpw_er : ((t.toFinset.erase i).sort (· ≤ ·)).Pairwise (· ≤ ·) :=
          Finset.pairwise_sort _ _
        have hsort' : ((j :: t).toFinset.erase i).sort (· ≤ ·) =
            j :: (t.toFinset.erase i).sort (· ≤ ·) := by
          refine sort_eq_of_perm_pairwise ?_ ?_
          · refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr ?_
            · refine List.nodup_cons.mpr ⟨?_, Finset.sort_nodup _ _⟩
              simp only [mem_sort, mem_erase, List.mem_toFinset, not_and]
              intro _ hjt; exact (lt_irrefl j) (hpw.1 j hjt)
            · intro x
              simp only [List.mem_cons, mem_sort, mem_toList, mem_erase, List.mem_toFinset]
              constructor
              · rintro (rfl | ⟨hne, hx⟩)
                · exact ⟨hij_ne.symm, Or.inl rfl⟩
                · exact ⟨hne, Or.inr hx⟩
              · rintro ⟨hne, rfl | hx⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hne, hx⟩
          · exact List.pairwise_cons.mpr ⟨fun a ha ↦ by
              simp only [mem_sort, mem_erase, List.mem_toFinset] at ha
              exact (hpw.1 a ha.2).le, hpw_er⟩
        simp only [hit, hi_mem, ↓reduceIte, hflt, hsort', List.map_cons, List.prod_cons,
          mul_smul_comm, ← neg_smul, pow_succ]
        congr 1; ring
      · have hi_not : i ∉ j :: t := by simp [hij_ne, hit]
        have hpw_ins : ((insert i t.toFinset).sort (· ≤ ·)).Pairwise (· ≤ ·) :=
          Finset.pairwise_sort _ _
        have hsort' : (insert i (j :: t).toFinset).sort (· ≤ ·) =
            j :: (insert i t.toFinset).sort (· ≤ ·) := by
          refine sort_eq_of_perm_pairwise ?_ ?_
          · refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr ?_
            · refine List.nodup_cons.mpr ⟨?_, Finset.sort_nodup _ _⟩
              simp only [mem_sort, mem_insert, List.mem_toFinset, not_or]
              exact ⟨hij_ne.symm, fun hjt ↦ (lt_irrefl j) (hpw.1 j hjt)⟩
            · intro x
              simp only [List.mem_cons, mem_sort, mem_toList, mem_insert, List.mem_toFinset]
              tauto
          · exact List.pairwise_cons.mpr ⟨fun a ha ↦ by
              simp only [mem_sort, mem_insert, List.mem_toFinset] at ha
              rcases ha with rfl | hat
              · exact hji.le
              · exact (hpw.1 a hat).le, hpw_ins⟩
        simp only [hit, hi_not, ↓reduceIte, hflt, hsort', List.map_cons, List.prod_cons,
          mul_smul_comm, ← neg_smul, pow_succ]
        congr 1; ring

private lemma gen_mul_sorted_prod {n : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    (g : Fin n → A) (c : ℝ)
    (hsq : ∀ i, g i * g i = c • (1 : A))
    (hanti : ∀ {i j}, i ≠ j → g i * g j = -(g j * g i))
    (i : Fin n) (I : Finset (Fin n)) :
    g i * ((I.sort (· ≤ ·)).map g).prod =
      if i ∈ I then
        (c * signLt i I) • (((I.erase i).sort (· ≤ ·)).map g).prod
      else
        signLt i I • (((insert i I).sort (· ≤ ·)).map g).prod := by
  have h := gen_mul_list_prod g c hsq hanti i (I.sort (· ≤ ·)) (sort_pairwise_lt I)
  have hlen : ((I.sort (· ≤ ·)).filter (fun j ↦ decide (j < i))).length =
      (I.filter (· < i)).card := by
    have hnd : ((I.sort (· ≤ ·)).filter (fun j ↦ decide (j < i))).Nodup :=
      (I.sort_nodup (· ≤ ·)).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext x
    simp
  rw [hlen, sort_toFinset] at h
  simpa only [mem_sort, signLt_def] using h

theorem extCoord_extGen_mul {n : ℕ} (I : Finset (Fin n)) (i : Fin n)
    (x : ExteriorAlgebra ℝ (Fin n → ℝ)) :
    extCoord n I (extGen n i * x) =
      if i ∈ I then signLt i I * extCoord n (I.erase i) x else 0 := by
  let b := (Pi.basisFun ℝ (Fin n)).ExteriorAlgebra
  have hbasis : ∀ J : Finset (Fin n),
      extCoord n I (extGen n i * b J) =
        if i ∈ I then signLt i I * extCoord n (I.erase i) (b J) else 0 := by
    intro J
    have hmul := gen_mul_sorted_prod (extGen n) 0
      (fun j ↦ by simp [extGen_def])
      (fun {a c} _ ↦ by
        rw [extGen_def, extGen_def]
        exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)) i J
    simp only [zero_mul, zero_smul] at hmul
    rw [show b J = ((J.sort (· ≤ ·)).map (extGen n)).prod from extProd_eq_sort_prod J, hmul]
    split_ifs with hiJ hiI₁ hiI₂
    · rw [map_zero, ← extProd_eq_sort_prod J, extCoord_basis]
      have hne : I.erase i ≠ J := fun h ↦ Finset.notMem_erase i I (h.symm ▸ hiJ)
      simp [hne]
    · rw [map_zero]
    · rw [map_smul, ← extProd_eq_sort_prod (insert i J), extCoord_basis,
        ← extProd_eq_sort_prod J, extCoord_basis, smul_eq_mul]
      have hiff : I = insert i J ↔ I.erase i = J :=
        ⟨fun h ↦ by rw [h, erase_insert hiJ], fun h ↦ by rw [← h, insert_erase hiI₂]⟩
      by_cases hIJ : I = insert i J
      · simp only [hIJ, erase_insert hiJ, ↓reduceIte, signLt_insert, mul_one]
      · simp only [hIJ, mt hiff.mpr hIJ, ↓reduceIte, mul_zero]
    · rw [map_smul, ← extProd_eq_sort_prod (insert i J), extCoord_basis, smul_eq_mul]
      have hne : I ≠ insert i J := fun h ↦ hiI₂ (h ▸ mem_insert_self i J)
      simp [hne]
  rw [← b.sum_repr x, Finset.mul_sum, map_sum, map_sum]
  split_ifs with hiI
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [Algebra.mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hbasis J]
    simp only [hiI, ↓reduceIte]
    ring
  · refine Finset.sum_eq_zero fun J _ ↦ ?_
    rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul, hbasis J]
    simp [hiI]

theorem cliffL_mul_cliffLProd_eq {n : ℕ} (i : Fin n) (I : Finset (Fin n)) :
    cliffL i * cliffLProd I =
      if i ∈ I then (-signLt i I) • cliffLProd (I.erase i)
      else signLt i I • cliffLProd (insert i I) := by
  have h := gen_mul_sorted_prod (cliffL (n := n)) (-1)
    (fun j ↦ by simp [cliffL_mul_self]) (fun {a b} hab ↦ cliffL_mul_of_ne hab) i I
  simpa only [cliffLProd_def, neg_one_mul] using h

/-- Extracts the right-Clifford continuous linear operator paired with `c_I` in the
`cliffordEndBasis` expansion `T = ∑_{I, J} α_{I, J} c_I ĉ_J`. -/
def cliffordRightPart (n : ℕ) (I : Finset (Fin n)) :
    Module.End ℝ (ExteriorSpace n) →ₗ[ℝ] (ExteriorSpace n →L[ℝ] ExteriorSpace n) :=
  ∑ J : Finset (Fin n),
    ((cliffordEndBasis n).coord (I, J)).smulRight (LinearMap.toContinuousLinearMap (cliffRProd J))

theorem cliffordRightPart_def (n : ℕ) (I : Finset (Fin n)) :
    cliffordRightPart n I = ∑ J : Finset (Fin n),
      ((cliffordEndBasis n).coord (I, J)).smulRight
        (LinearMap.toContinuousLinearMap (cliffRProd J)) := by rfl

@[simp]
theorem cliffordRightPart_cliffLProd_mul_cliffRProd {n : ℕ} (I I₀ J₀ : Finset (Fin n)) :
    cliffordRightPart n I (cliffLProd I₀ * cliffRProd J₀) =
      if I = I₀ then LinearMap.toContinuousLinearMap (cliffRProd J₀) else 0 := by
  rw [cliffordRightPart_def, LinearMap.sum_apply, ← cliffordEndBasis_apply]
  by_cases hI : I = I₀
  · subst hI
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single J₀]
    · simp only [LinearMap.smulRight_apply, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_eq_same, one_smul]
    · intro J _ hne
      have hne' : (I, J) ≠ (I, J₀) := fun h ↦ hne (Prod.mk.inj h).2
      simp only [LinearMap.smulRight_apply, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_eq_of_ne hne', zero_smul]
    · intro h; exact absurd (mem_univ _) h
  · simp only [hI, ↓reduceIte]
    refine Finset.sum_eq_zero fun J _ ↦ ?_
    have hne : (I, J) ≠ (I₀, J₀) := fun h ↦ hI (Prod.mk.inj h).1
    simp only [LinearMap.smulRight_apply, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_eq_of_ne hne, zero_smul]

@[simp]
theorem cliffordRightPart_one {n : ℕ} (I : Finset (Fin n)) :
    cliffordRightPart n I (1 : Module.End ℝ (ExteriorSpace n)) =
      if I = ∅ then (1 : ExteriorSpace n →L[ℝ] ExteriorSpace n) else 0 := by
  have h1 : (1 : Module.End ℝ (ExteriorSpace n)) = cliffLProd (∅ : Finset (Fin n)) *
      cliffRProd (∅ : Finset (Fin n)) := by simp
  rw [h1, cliffordRightPart_cliffLProd_mul_cliffRProd, cliffRProd_empty]
  rfl

theorem cliffordRightPart_cliffL_mul {n : ℕ} (I : Finset (Fin n)) (i : Fin n)
    (T : Module.End ℝ (ExteriorSpace n)) :
    cliffordRightPart n I (cliffL i * T) =
      if i ∈ I then signLt i I • cliffordRightPart n (I.erase i) T
      else (-signLt i I) • cliffordRightPart n (insert i I) T := by
  have hbasis : ∀ p : Finset (Fin n) × Finset (Fin n),
      cliffordRightPart n I (cliffL i * cliffordEndBasis n p) =
        if i ∈ I then signLt i I • cliffordRightPart n (I.erase i) (cliffordEndBasis n p)
        else (-signLt i I) • cliffordRightPart n (insert i I) (cliffordEndBasis n p) := by
    rintro ⟨I₀, J₀⟩
    rw [cliffordEndBasis_apply, ← mul_assoc, cliffL_mul_cliffLProd_eq]
    split_ifs with hiI₀ hiI₁ hiI₂
    · rw [smul_mul_assoc, map_smul, cliffordRightPart_cliffLProd_mul_cliffRProd,
        cliffordRightPart_cliffLProd_mul_cliffRProd]
      have hne1 : I ≠ I₀.erase i := fun h ↦ Finset.notMem_erase i I₀ (h ▸ hiI₁)
      have hne2 : I.erase i ≠ I₀ := fun h ↦ Finset.notMem_erase i I (h ▸ hiI₀)
      simp [hne1, hne2]
    · rw [smul_mul_assoc, map_smul, cliffordRightPart_cliffLProd_mul_cliffRProd,
        cliffordRightPart_cliffLProd_mul_cliffRProd]
      have hiff : I = I₀.erase i ↔ insert i I = I₀ :=
        ⟨fun h ↦ by rw [h, insert_erase hiI₀], fun h ↦ by rw [← h, erase_insert hiI₁]⟩
      by_cases hEq : I = I₀.erase i
      · simp only [hEq, insert_erase hiI₀, ↓reduceIte, signLt_erase]
      · simp only [hEq, mt hiff.mpr hEq, ↓reduceIte, smul_zero]
    · rw [smul_mul_assoc, map_smul, cliffordRightPart_cliffLProd_mul_cliffRProd,
        cliffordRightPart_cliffLProd_mul_cliffRProd]
      have hiff : I = insert i I₀ ↔ I.erase i = I₀ :=
        ⟨fun h ↦ by rw [h, erase_insert hiI₀], fun h ↦ by rw [← h, insert_erase hiI₂]⟩
      by_cases hEq : I = insert i I₀
      · simp only [hEq, erase_insert hiI₀, ↓reduceIte, signLt_insert]
      · simp only [hEq, mt hiff.mpr hEq, ↓reduceIte, smul_zero]
    · rw [smul_mul_assoc, map_smul, cliffordRightPart_cliffLProd_mul_cliffRProd,
        cliffordRightPart_cliffLProd_mul_cliffRProd]
      have hne1 : I ≠ insert i I₀ := fun h ↦ hiI₂ (h ▸ mem_insert_self i I₀)
      have hne2 : insert i I ≠ I₀ := fun h ↦ hiI₀ (h ▸ mem_insert_self i I)
      simp [hne1, hne2]
  rw [← (cliffordEndBasis n).sum_repr T, Finset.mul_sum, map_sum]
  split_ifs with hiI
  · rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mul_smul_comm, map_smul, map_smul, hbasis p]
    simp only [hiI, ↓reduceIte]
    rw [smul_comm]
  · rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mul_smul_comm, map_smul, map_smul, hbasis p]
    simp only [hiI, ↓reduceIte]
    rw [smul_comm]

theorem cliffordRightPart_cliffR_mul_cliffR_mul {n : ℕ} (I : Finset (Fin n)) (p q : Fin n)
    (T : Module.End ℝ (ExteriorSpace n)) :
    cliffordRightPart n I ((cliffR p * cliffR q) * T) =
      (LinearMap.toContinuousLinearMap (cliffR p) * LinearMap.toContinuousLinearMap (cliffR q)) *
        cliffordRightPart n I T := by
  have hbasis : ∀ x : Finset (Fin n) × Finset (Fin n),
      cliffordRightPart n I ((cliffR p * cliffR q) * cliffordEndBasis n x) =
        (LinearMap.toContinuousLinearMap (cliffR p) * LinearMap.toContinuousLinearMap (cliffR q)) *
          cliffordRightPart n I (cliffordEndBasis n x) := by
    rintro ⟨I₀, J₀⟩
    rw [cliffordEndBasis_apply]
    have hcomm : (cliffR p * cliffR q) * (cliffLProd I₀ * cliffRProd J₀) =
        cliffLProd I₀ * ((cliffR p * cliffR q) * cliffRProd J₀) := by
      rw [mul_assoc, ← mul_assoc (cliffR q), cliffR_mul_cliffLProd, smul_mul_assoc, mul_smul_comm,
        ← mul_assoc (cliffR p), ← mul_assoc (cliffR p), cliffR_mul_cliffLProd,
        smul_mul_assoc, smul_mul_assoc, smul_smul, ← pow_add, ← two_mul,
        pow_mul, neg_one_sq, one_pow, one_smul,
        mul_assoc (cliffLProd I₀), mul_assoc (cliffLProd I₀)]
    obtain ⟨s₁, _, h₁⟩ := cliffRProd_mul_cliffRProd_exists_sign {q} J₀
    obtain ⟨s₂, _, h₂⟩ := cliffRProd_mul_cliffRProd_exists_sign {p} (symmDiff {q} J₀)
    have hprod : (cliffR p * cliffR q) * cliffRProd J₀ =
        (s₁ * s₂) • cliffRProd (symmDiff {p} (symmDiff {q} J₀)) := by
      rw [mul_assoc, ← cliffRProd_singleton q, h₁, mul_smul_comm,
        ← cliffRProd_singleton p, h₂, smul_smul]
    rw [hcomm, hprod, mul_smul_comm, map_smul, cliffordRightPart_cliffLProd_mul_cliffRProd,
      cliffordRightPart_cliffLProd_mul_cliffRProd]
    split_ifs with hI
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      exact congrArg (fun f : Module.End ℝ (ExteriorSpace n) ↦ f v) hprod.symm
    · simp
  rw [← (cliffordEndBasis n).sum_repr T, Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hbasis x]

/-- Berezin supertrace identity in terms of `cliffordRightPart`:
`tr_{Λ•}(τ * T) = (-1)^k * tr_{Λ•}(cliffordRightPart (4 * k) univ T)`. -/
theorem trace_signatureChirality_eq_trace_cliffordRightPart {k : ℕ}
    (T : Module.End ℝ (ExteriorSpace (4 * k))) :
    LinearMap.trace ℝ (ExteriorSpace (4 * k)) (signatureChirality k * T) =
      (-1 : ℝ) ^ k *
        LinearMap.trace ℝ (ExteriorSpace (4 * k))
          (cliffordRightPart (4 * k) Finset.univ T).toLinearMap := by
  have hbasis : ∀ x : Finset (Fin (4 * k)) × Finset (Fin (4 * k)),
      LinearMap.trace ℝ (ExteriorSpace (4 * k))
          (signatureChirality k * cliffordEndBasis (4 * k) x) =
        (-1 : ℝ) ^ k *
          LinearMap.trace ℝ (ExteriorSpace (4 * k))
            (cliffordRightPart (4 * k) Finset.univ (cliffordEndBasis (4 * k) x)).toLinearMap := by
    rintro ⟨I₀, J₀⟩
    rw [cliffordEndBasis_apply, trace_signatureChirality_mul_clifford,
      cliffordRightPart_cliffLProd_mul_cliffRProd]
    by_cases hI : Finset.univ = I₀
    · subst hI
      simp only [↓reduceIte]
      have htr : LinearMap.trace ℝ (ExteriorSpace (4 * k))
          (LinearMap.toContinuousLinearMap (cliffRProd J₀)).toLinearMap =
          if J₀ = ∅ then (2 : ℝ) ^ (4 * k) else 0 := by
        simpa using trace_cliffLProd_mul_cliffRProd (∅ : Finset (Fin (4 * k))) J₀
      rw [htr]
      by_cases hJ : J₀ = ∅ <;> simp [hJ]
    · have hI' : I₀ ≠ Finset.univ := Ne.symm hI
      simp [hI, hI']
  rw [← (cliffordEndBasis (4 * k)).sum_repr T, Finset.mul_sum, map_sum, map_sum]
  rw [show (∑ x, cliffordRightPart (4 * k) Finset.univ
        (((cliffordEndBasis (4 * k)).repr T) x • cliffordEndBasis (4 * k) x)).toLinearMap =
      ∑ x, (cliffordRightPart (4 * k) Finset.univ
        (((cliffordEndBasis (4 * k)).repr T) x • cliffordEndBasis (4 * k) x)).toLinearMap from
      map_sum (ContinuousLinearMap.coeLM ℝ) _ _, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_smul_comm, map_smul, map_smul, ContinuousLinearMap.toLinearMap_smul, map_smul,
    smul_eq_mul, smul_eq_mul, hbasis x]
  ring

/-- Linear isomorphism sending a matrix in the standard basis of `ExteriorSpace n` to a
continuous linear operator on `ExteriorSpace n`. -/
def matToCLM (n : ℕ) :
    Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ →ₗ[ℝ]
      (ExteriorSpace n →L[ℝ] ExteriorSpace n) :=
  (LinearMap.toContinuousLinearMap.toLinearMap).comp
    (Matrix.toLin (EuclideanSpace.basisFun (Finset (Fin n)) ℝ).toBasis
      (EuclideanSpace.basisFun (Finset (Fin n)) ℝ).toBasis).toLinearMap

theorem matToCLM_def (n : ℕ) :
    matToCLM n = (LinearMap.toContinuousLinearMap.toLinearMap).comp
      (Matrix.toLin (EuclideanSpace.basisFun (Finset (Fin n)) ℝ).toBasis
        (EuclideanSpace.basisFun (Finset (Fin n)) ℝ).toBasis).toLinearMap := by rfl

@[simp]
theorem matToCLM_one (n : ℕ) :
    matToCLM n (1 : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ) = 1 := by
  ext v S
  simp [matToCLM_def, Matrix.toLin_one]

theorem matToCLM_mul {n : ℕ} (A B : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ) :
    matToCLM n (A * B) = matToCLM n A * matToCLM n B := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change Matrix.toLin (EuclideanSpace.basisFun (Finset (Fin n)) ℝ).toBasis
      (EuclideanSpace.basisFun (Finset (Fin n)) ℝ).toBasis (A * B) v =
    (Matrix.toLin (EuclideanSpace.basisFun (Finset (Fin n)) ℝ).toBasis
      (EuclideanSpace.basisFun (Finset (Fin n)) ℝ).toBasis A ∘ₗ
    Matrix.toLin (EuclideanSpace.basisFun (Finset (Fin n)) ℝ).toBasis
      (EuclideanSpace.basisFun (Finset (Fin n)) ℝ).toBasis B) v
  rw [Matrix.toLin_mul _ (EuclideanSpace.basisFun (Finset (Fin n)) ℝ).toBasis _ A B]

@[simp]
theorem matToCLM_cliffRMatrix (n : ℕ) (i : Fin n) :
    matToCLM n (cliffRMatrix n i) = LinearMap.toContinuousLinearMap (cliffR i) := by
  ext v S
  simp [matToCLM_def, cliffRMatrix_def, Matrix.toLin_toMatrix]

theorem trace_matToCLM {n : ℕ} (A : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ) :
    LinearMap.trace ℝ (ExteriorSpace n) (matToCLM n A).toLinearMap = Matrix.trace A := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Finset (Fin n)) ℝ).toBasis]
  simp [matToCLM_def, LinearMap.toMatrix_toLin]

/-- Coercion of a finite sum in `EvenExterior n` to `ExteriorAlgebra ℝ (Fin n → ℝ)`. -/
theorem evenExterior_coe_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EvenExterior n) :
    ((∑ a ∈ s, f a : EvenExterior n) : ExteriorAlgebra ℝ (Fin n → ℝ)) =
      ∑ a ∈ s, (f a : ExteriorAlgebra ℝ (Fin n → ℝ)) :=
  map_sum (EvenExterior n).val f s

/-- Polynomial symbol readout: extracts the `e^I`-coefficient of `P(x)` as a continuous linear
operator on `ExteriorSpace n`. -/
def polySymbol {n : ℕ}
    (P : Matrix (Finset (Fin n)) (Finset (Fin n)) (MvPolynomial (Fin n) (EvenExterior n)))
    (I : Finset (Fin n)) (x : Fin n → ℝ) :
    ExteriorSpace n →L[ℝ] ExteriorSpace n :=
  matToCLM n (P.map fun q ↦
    extCoord n I ((evalVec x q : EvenExterior n) : ExteriorAlgebra ℝ (Fin n → ℝ)))

theorem polySymbol_def {n : ℕ}
    (P : Matrix (Finset (Fin n)) (Finset (Fin n)) (MvPolynomial (Fin n) (EvenExterior n)))
    (I : Finset (Fin n)) (x : Fin n → ℝ) :
    polySymbol P I x = matToCLM n (P.map fun q ↦
      extCoord n I ((evalVec x q : EvenExterior n) : ExteriorAlgebra ℝ (Fin n → ℝ))) := by rfl

theorem polySymbol_one {n : ℕ} (I : Finset (Fin n)) (x : Fin n → ℝ) :
    polySymbol (1 : Matrix (Finset (Fin n)) (Finset (Fin n))
      (MvPolynomial (Fin n) (EvenExterior n))) I x =
      if I = ∅ then 1 else 0 := by
  rw [polySymbol_def]
  have hmap : (1 : Matrix (Finset (Fin n)) (Finset (Fin n))
      (MvPolynomial (Fin n) (EvenExterior n))).map (fun q ↦
        extCoord n I ((evalVec x q : EvenExterior n) : ExteriorAlgebra ℝ (Fin n → ℝ))) =
      if I = ∅ then 1 else 0 := by
    ext S₁ S₂
    by_cases hS : S₁ = S₂
    · subst hS
      simp only [Matrix.map_apply, Matrix.one_apply_eq, map_one, OneMemClass.coe_one, extCoord_one]
      split_ifs <;> simp
    · simp only [Matrix.map_apply, Matrix.one_apply_ne hS, map_zero, ZeroMemClass.coe_zero]
      split_ifs <;> simp [Matrix.one_apply_ne hS]
  rw [hmap]
  split_ifs <;> simp

theorem polySymbol_add {n : ℕ}
    (P Q : Matrix (Finset (Fin n)) (Finset (Fin n)) (MvPolynomial (Fin n) (EvenExterior n)))
    (I : Finset (Fin n)) (x : Fin n → ℝ) :
    polySymbol (P + Q) I x = polySymbol P I x + polySymbol Q I x := by
  rw [polySymbol_def, polySymbol_def, polySymbol_def, ← map_add]
  congr 1; ext S₁ S₂; simp

theorem polySymbol_neg {n : ℕ}
    (P : Matrix (Finset (Fin n)) (Finset (Fin n)) (MvPolynomial (Fin n) (EvenExterior n)))
    (I : Finset (Fin n)) (x : Fin n → ℝ) :
    polySymbol (-P) I x = -polySymbol P I x := by
  rw [polySymbol_def, polySymbol_def, ← map_neg]
  congr 1; ext S₁ S₂; simp

theorem polySymbol_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → Matrix (Finset (Fin n)) (Finset (Fin n)) (MvPolynomial (Fin n) (EvenExterior n)))
    (I : Finset (Fin n)) (x : Fin n → ℝ) :
    polySymbol (∑ a ∈ s, P a) I x = ∑ a ∈ s, polySymbol (P a) I x := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [sum_empty, sum_empty, polySymbol_def]
    convert map_zero (matToCLM n)
    ext S₁ S₂; simp
  | cons a s ha ih =>
    rw [sum_cons, sum_cons, polySymbol_add, ih]

private lemma evalVec_real_smul {n : ℕ} (x : Fin n → ℝ) (c : ℝ)
    (f : MvPolynomial (Fin n) (EvenExterior n)) :
    evalVec x (c • f) = c • evalVec x f := by
  rw [Algebra.smul_def, Algebra.smul_def,
    show algebraMap ℝ (MvPolynomial (Fin n) (EvenExterior n)) c =
      MvPolynomial.C (algebraMap ℝ (EvenExterior n) c) from rfl,
    map_mul, evalVec_C]

private lemma C_real_smul {n : ℕ} (c : ℝ) (r : EvenExterior n) :
    (MvPolynomial.C (c • r) : MvPolynomial (Fin n) (EvenExterior n)) =
      c • MvPolynomial.C r := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  rfl

theorem polySymbol_smul {n : ℕ} (c : ℝ)
    (P : Matrix (Finset (Fin n)) (Finset (Fin n)) (MvPolynomial (Fin n) (EvenExterior n)))
    (I : Finset (Fin n)) (x : Fin n → ℝ) :
    polySymbol (c • P) I x = c • polySymbol P I x := by
  rw [polySymbol_def, polySymbol_def, ← map_smul]
  congr 1; ext S₁ S₂
  simp only [Matrix.map_apply, Matrix.smul_apply, evalVec_real_smul, SetLike.val_smul, map_smul,
    smul_eq_mul]

private lemma polySymbol_X_mul {n : ℕ} (b : Fin n)
    (P : Matrix (Finset (Fin n)) (Finset (Fin n)) (MvPolynomial (Fin n) (EvenExterior n)))
    (I : Finset (Fin n)) (x : Fin n → ℝ) :
    polySymbol (P.map fun f ↦ MvPolynomial.X b * f) I x = x b • polySymbol P I x := by
  rw [polySymbol_def, polySymbol_def, ← map_smul]
  congr 1; ext S₁ S₂
  simp only [Matrix.map_apply, Matrix.smul_apply, map_mul, evalVec_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, SetLike.val_smul, map_smul,
    smul_eq_mul]

/-- Readout of a matrix over `EvenExterior n` as an `ExteriorSpace n →L[ℝ] ExteriorSpace n`. -/
def matExtReadout (n : ℕ) (I : Finset (Fin n)) :
    Matrix (Finset (Fin n)) (Finset (Fin n)) (EvenExterior n) →ₗ[ℝ]
      (ExteriorSpace n →L[ℝ] ExteriorSpace n) where
  toFun M := matToCLM n (M.map fun r ↦ extCoord n I (r : ExteriorAlgebra ℝ (Fin n → ℝ)))
  map_add' A B := by
    rw [← map_add]; congr 1; ext S₁ S₂; simp
  map_smul' c A := by
    rw [RingHom.id_apply, ← map_smul]; congr 1; ext S₁ S₂; simp

theorem polySymbol_eq_matExtReadout {n : ℕ}
    (P : Matrix (Finset (Fin n)) (Finset (Fin n)) (MvPolynomial (Fin n) (EvenExterior n)))
    (I : Finset (Fin n)) (x : Fin n → ℝ) :
    polySymbol P I x = matExtReadout n I (P.map (evalVec x)) := by
  rfl

/-- Exterior wedge action of `extGen n i` on a symbol family `S`. -/
def extSymMul {n : ℕ} (i : Fin n)
    (S : Finset (Fin n) → (Fin n → ℝ) → (ExteriorSpace n →L[ℝ] ExteriorSpace n))
    (I : Finset (Fin n)) (x : Fin n → ℝ) :
    ExteriorSpace n →L[ℝ] ExteriorSpace n :=
  if i ∈ I then signLt i I • S (I.erase i) x else 0

theorem extSymMul_def {n : ℕ} (i : Fin n)
    (S : Finset (Fin n) → (Fin n → ℝ) → (ExteriorSpace n →L[ℝ] ExteriorSpace n))
    (I : Finset (Fin n)) (x : Fin n → ℝ) :
    extSymMul i S I x = if i ∈ I then signLt i I • S (I.erase i) x else 0 := by rfl

theorem polySymbol_pderiv {n : ℕ}
    (P : Matrix (Finset (Fin n)) (Finset (Fin n)) (MvPolynomial (Fin n) (EvenExterior n)))
    (I : Finset (Fin n)) (a : Fin n) (x : Fin n → ℝ) :
    fderiv ℝ (polySymbol P I) x (Pi.single a 1) =
      polySymbol (P.map (MvPolynomial.pderiv a)) I x := by
  let Lentry (S₁ S₂ : Finset (Fin n)) :
      EvenExterior n →ₗ[ℝ] (ExteriorSpace n →L[ℝ] ExteriorSpace n) :=
    { toFun := fun r ↦ matToCLM n (Matrix.single S₁ S₂ (extCoord n I r.1))
      map_add' := fun u v ↦ by
        rw [← map_add]; congr 1; ext a₁ a₂
        simp only [Matrix.single, Matrix.add_apply, Matrix.of_apply]
        split_ifs <;> simp
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, ← map_smul]; congr 1; ext a₁ a₂
        simp only [Matrix.single, Matrix.smul_apply, Matrix.of_apply, SetLike.val_smul, map_smul,
          smul_eq_mul]
        split_ifs <;> simp }
  have hdecomp : ∀ (Q : Matrix (Finset (Fin n)) (Finset (Fin n))
      (MvPolynomial (Fin n) (EvenExterior n))) (y : Fin n → ℝ),
      polySymbol Q I y = ∑ S₁ : Finset (Fin n), ∑ S₂ : Finset (Fin n),
        Lentry S₁ S₂ (evalVec y (Q S₁ S₂)) := by
    intro Q y
    rw [polySymbol_def]
    simp only [Lentry, LinearMap.coe_mk, AddHom.coe_mk, ← map_sum]
    congr 1
    ext a₁ a₂
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.single, Matrix.of_apply]
    rw [Finset.sum_eq_single a₁]
    · simp
    · intro b₁ _ hne; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hfun : polySymbol P I = fun y ↦ ∑ S₁ : Finset (Fin n), ∑ S₂ : Finset (Fin n),
      Lentry S₁ S₂ (evalVec y (P S₁ S₂)) := funext (hdecomp P)
  have hfderiv : HasFDerivAt (polySymbol P I)
      (∑ S₁ : Finset (Fin n), ∑ S₂ : Finset (Fin n),
        ∑ c : Fin n,
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) c).smulRight
            (Lentry S₁ S₂ (evalVec x (MvPolynomial.pderiv c (P S₁ S₂))))) x := by
    rw [hfun]
    exact HasFDerivAt.fun_sum fun S₁ _ ↦ HasFDerivAt.fun_sum fun S₂ _ ↦
      hasFDerivAt_comp_evalVec (Lentry S₁ S₂) (P S₁ S₂) x
  rw [hfderiv.fderiv, hdecomp (P.map (MvPolynomial.pderiv a)) x]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  refine Finset.sum_congr rfl fun S₁ _ ↦ Finset.sum_congr rfl fun S₂ _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp [Pi.single_eq_same]
  · intro c _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem polySymbol_C_extGen_mul_extGen_mul {n : ℕ} (p q : Fin n)
    (P : Matrix (Finset (Fin n)) (Finset (Fin n)) (MvPolynomial (Fin n) (EvenExterior n)))
    (I : Finset (Fin n)) (x : Fin n → ℝ) :
    polySymbol (P.map fun f ↦
      MvPolynomial.C (⟨extGen n p * extGen n q, extGen_mul_mem_evenExterior n p q⟩ :
        EvenExterior n) * f) I x =
      extSymMul p (extSymMul q (polySymbol P)) I x := by
  rw [extSymMul_def, polySymbol_def]
  by_cases hp : p ∈ I
  · simp only [hp, ↓reduceIte, extSymMul_def]
    by_cases hq : q ∈ I.erase p
    · simp only [hq, ↓reduceIte, polySymbol_def, ← map_smul]
      congr 1; ext S₁ S₂
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, evalVec_C,
        Subalgebra.coe_mul, mul_assoc, extCoord_extGen_mul, hp, hq, ↓reduceIte]
    · simp only [hq, ↓reduceIte, smul_zero]
      convert map_zero (matToCLM n)
      ext S₁ S₂
      simp only [Matrix.map_apply, Matrix.zero_apply, map_mul, evalVec_C, Subalgebra.coe_mul,
        mul_assoc, extCoord_extGen_mul, hp, hq, ↓reduceIte, mul_zero]
  · simp only [hp, ↓reduceIte]
    convert map_zero (matToCLM n)
    ext S₁ S₂
    simp only [Matrix.map_apply, Matrix.zero_apply, map_mul, evalVec_C, Subalgebra.coe_mul,
      mul_assoc, extCoord_extGen_mul, hp, ↓reduceIte]

private lemma polySymbol_C_twoForm_mul {n : ℕ} (η : EvenExterior n) (c : Fin n → Fin n → ℝ)
    (hη : (η : ExteriorAlgebra ℝ (Fin n → ℝ)) =
      (1 / 2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, c i j • (extGen n i * extGen n j))
    (P : Matrix (Finset (Fin n)) (Finset (Fin n)) (MvPolynomial (Fin n) (EvenExterior n)))
    (I : Finset (Fin n)) (x : Fin n → ℝ) :
    polySymbol (P.map fun f ↦ MvPolynomial.C η * f) I x =
      (1 / 2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n,
        c i j • extSymMul i (extSymMul j (polySymbol P)) I x := by
  have hη_eq : η = (1 / 2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n,
      c i j • (⟨extGen n i * extGen n j, extGen_mul_mem_evenExterior n i j⟩ :
        EvenExterior n) := Subtype.ext (by
    rw [hη, SetLike.val_smul, evenExterior_coe_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [evenExterior_coe_sum]
    refine Finset.sum_congr rfl fun j _ ↦ rfl)
  have h1 : P.map (fun f ↦ MvPolynomial.C η * f) =
      (1 / 2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, c i j •
        P.map (fun f ↦ MvPolynomial.C (⟨extGen n i * extGen n j,
          extGen_mul_mem_evenExterior n i j⟩ : EvenExterior n) * f) := by
    refine Matrix.ext fun S₁ S₂ ↦ ?_
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.sum_apply, hη_eq,
      C_real_smul, map_sum, Finset.sum_mul, smul_mul_assoc]
  rw [h1, polySymbol_smul, polySymbol_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [polySymbol_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [polySymbol_smul, polySymbol_C_extGen_mul_extGen_mul]

theorem polySymbol_covDerivOp {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (Ω : Matrix (Fin n) (Fin n) (EvenExterior n))
    (hΩ : ∀ a b : Fin n, (Ω a b : ExteriorAlgebra ℝ (Fin n → ℝ)) =
      (1 / 2 : ℝ) • ∑ p : Fin n, ∑ q : Fin n, R p q a b • (extGen n p * extGen n q))
    (P : Matrix (Finset (Fin n)) (Finset (Fin n)) (MvPolynomial (Fin n) (EvenExterior n)))
    (a : Fin n) (I : Finset (Fin n)) (x : Fin n → ℝ) :
    polySymbol (P.map (covDerivOp Ω a)) I x =
      fderiv ℝ (polySymbol P I) x (Pi.single a 1) +
        (1 / 4 : ℝ) • ∑ b : Fin n, x b •
          ((1 / 2 : ℝ) • ∑ p : Fin n, ∑ q : Fin n,
            R p q a b • extSymMul p (extSymMul q (polySymbol P)) I x) := by
  have hcov : P.map (covDerivOp Ω a) = P.map (MvPolynomial.pderiv a) +
      (1 / 4 : ℝ) • ∑ b : Fin n,
        (P.map fun f ↦ MvPolynomial.C (Ω a b) * f).map (fun f ↦ MvPolynomial.X b * f) := by
    refine Matrix.ext fun S₁ S₂ ↦ ?_
    have hcov_def : ∀ f : MvPolynomial (Fin n) (EvenExterior n),
        covDerivOp Ω a f = MvPolynomial.pderiv a f +
          ((1 / 4 : ℝ) • ∑ b : Fin n, MvPolynomial.C (Ω a b) * MvPolynomial.X b) * f :=
      fun _ ↦ rfl
    simp only [hcov_def, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sum_apply, Finset.sum_mul, smul_mul_assoc]
    congr 2
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hcov, polySymbol_add, polySymbol_pderiv, polySymbol_smul, polySymbol_sum]
  congr 2
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [polySymbol_X_mul, polySymbol_C_twoForm_mul (Ω a b) (fun p q ↦ R p q a b) (hΩ a b)]

theorem polySymbol_cliffQuadMat_mul {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (Ω : Matrix (Fin n) (Fin n) (EvenExterior n))
    (hΩ : ∀ p q : Fin n, (Ω p q : ExteriorAlgebra ℝ (Fin n → ℝ)) =
      (1 / 2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, R i j p q • (extGen n i * extGen n j))
    (P : Matrix (Finset (Fin n)) (Finset (Fin n)) (MvPolynomial (Fin n) (EvenExterior n)))
    (I : Finset (Fin n)) (x : Fin n → ℝ) :
    polySymbol ((cliffQuadMat Ω).map MvPolynomial.C * P) I x =
      (1 / 8 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        R i j p q • extSymMul i (extSymMul j
          (fun I' y ↦ (LinearMap.toContinuousLinearMap (cliffR p) *
            LinearMap.toContinuousLinearMap (cliffR q)) * polySymbol P I' y)) I x := by
  have hterm : ∀ p q : Fin n,
      polySymbol (((cliffRMatrix n p * cliffRMatrix n q).map
          (fun r : ℝ ↦ MvPolynomial.C (algebraMap ℝ (EvenExterior n) r))) *
          (P.map fun f ↦ MvPolynomial.C (Ω p q) * f)) I x =
        (LinearMap.toContinuousLinearMap (cliffR p) *
          LinearMap.toContinuousLinearMap (cliffR q)) *
          polySymbol (P.map fun f ↦ MvPolynomial.C (Ω p q) * f) I x := by
    intro p q
    rw [polySymbol_def, polySymbol_def, ← matToCLM_cliffRMatrix, ← matToCLM_cliffRMatrix,
      ← matToCLM_mul, ← matToCLM_mul]
    congr 1
    refine Matrix.ext fun S₁ S₂ ↦ ?_
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, evalVec_C,
      evenExterior_coe_sum, Subalgebra.coe_mul, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, SetLike.val_smul, map_smul, smul_eq_mul]
  have hmat : (cliffQuadMat Ω).map MvPolynomial.C * P =
      (1 / 4 : ℝ) • ∑ p : Fin n, ∑ q : Fin n,
        ((cliffRMatrix n p * cliffRMatrix n q).map
          (fun r : ℝ ↦ MvPolynomial.C (algebraMap ℝ (EvenExterior n) r))) *
          (P.map fun f ↦ MvPolynomial.C (Ω p q) * f) := by
    refine Matrix.ext fun S₁ S₂ ↦ ?_
    simp only [cliffQuadMat_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.map_apply,
      Matrix.mul_apply, map_sum, C_real_smul, smul_mul_assoc, ← Finset.smul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    refine Finset.sum_congr rfl fun S₃ _ ↦ ?_
    simp only [smul_eq_mul, map_mul, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S₄ _ ↦ ?_
    ring
  rw [hmat, polySymbol_smul, polySymbol_sum]
  simp_rw [polySymbol_sum, hterm]
  have hmul_ext : ∀ (A : ExteriorSpace n →L[ℝ] ExteriorSpace n) (i j : Fin n),
      A * extSymMul i (extSymMul j (polySymbol P)) I x =
        extSymMul i (extSymMul j (fun I' y ↦ A * polySymbol P I' y)) I x := by
    intro A i j
    simp only [extSymMul_def]
    split_ifs
    · rw [mul_smul_comm, mul_smul_comm]
    · simp
    · simp
  have hΩ_sym : ∀ p q : Fin n,
      polySymbol (P.map fun f ↦ MvPolynomial.C (Ω p q) * f) I x =
        (1 / 2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n,
          R i j p q • extSymMul i (extSymMul j (polySymbol P)) I x :=
    fun p q ↦ polySymbol_C_twoForm_mul (Ω p q) (fun i j ↦ R i j p q) (hΩ p q) P I x
  simp_rw [hΩ_sym, mul_smul_comm, Finset.mul_sum, mul_smul_comm, hmul_ext, ← Finset.smul_sum,
    smul_smul]
  rw [show (1 / 4 : ℝ) * (1 / 2 : ℝ) = 1 / 8 by ring]
  congr 1
  have hswap : ∀ (F : Fin n → Fin n → Fin n → Fin n → (ExteriorSpace n →L[ℝ] ExteriorSpace n)),
      ∑ p : Fin n, ∑ q : Fin n, ∑ i : Fin n, ∑ j : Fin n, F p q i j =
        ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, F p q i j := by
    intro F
    have h1 (p : Fin n) : ∑ q : Fin n, ∑ i : Fin n, ∑ j : Fin n, F p q i j =
        ∑ i : Fin n, ∑ j : Fin n, ∑ q : Fin n, F p q i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  exact hswap _

end CliffordRightSymbol

/-! ### 2. Smooth Getzler rescaling calculus on normal balls -/

section GetzlerRescalingCalculus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Coordinate map `ℝ^n → T_p M` attached to an orthonormal basis `b`. -/
def coordVec {n : ℕ} {p : M} (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    (x : Fin n → ℝ) : TangentSpace I p :=
  ∑ i : Fin n, x i • b i

theorem coordVec_def {n : ℕ} {p : M} (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    (x : Fin n → ℝ) : coordVec b x = ∑ i : Fin n, x i • b i := by rfl

@[simp]
theorem coordVec_zero {n : ℕ} {p : M} (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)) :
    coordVec b 0 = 0 := by
  simp [coordVec_def]

@[simp]
theorem coordVec_single {n : ℕ} {p : M} (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    (i : Fin n) : coordVec b (Pi.single i 1) = b i := by
  rw [coordVec_def, Finset.sum_eq_single i]
  · simp [Pi.single_eq_same]
  · intro j _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact absurd (mem_univ _) h

theorem coordVec_smul {n : ℕ} {p : M} (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    (c : ℝ) (x : Fin n → ℝ) : coordVec b (c • x) = c • coordVec b x := by
  simp [coordVec_def, Finset.smul_sum, smul_smul]

theorem coordVec_add {n : ℕ} {p : M} (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    (x y : Fin n → ℝ) : coordVec b (x + y) = coordVec b x + coordVec b y := by
  simp [coordVec_def, add_smul, Finset.sum_add_distrib]

theorem contDiff_coordVec {n : ℕ} {p : M} (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)) :
    ContDiff ℝ ∞ (coordVec b) :=
  ContDiff.sum fun i _ ↦ (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).smul contDiff_const

/-- Open rescaling domain `Ω_{r₁} = {(u, x) | ‖coordVec b (u • x)‖ < r₁}`. -/
def getzlerDom {n : ℕ} {p : M} (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    (r₁ : ℝ) : Set (ℝ × (Fin n → ℝ)) :=
  {q | coordVec b (q.1 • q.2) ∈ Metric.ball (0 : TangentSpace I p) r₁}

theorem getzlerDom_def {n : ℕ} {p : M} (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    (r₁ : ℝ) :
    getzlerDom b r₁ =
      {q | coordVec b (q.1 • q.2) ∈ Metric.ball (0 : TangentSpace I p) r₁} := by
  rfl

theorem isOpen_getzlerDom {n : ℕ} {p : M} (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    (r₁ : ℝ) : IsOpen (getzlerDom b r₁) :=
  Metric.isOpen_ball.preimage
    ((contDiff_coordVec b).continuous.comp (continuous_fst.smul continuous_snd))

theorem mem_getzlerDom_zero_left {n : ℕ} {p : M}
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (x : Fin n → ℝ) : ((0 : ℝ), x) ∈ getzlerDom b r₁ := by
  simp [getzlerDom_def, hr₁]

theorem mem_getzlerDom_zero_right {n : ℕ} {p : M}
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (u : ℝ) : (u, (0 : Fin n → ℝ)) ∈ getzlerDom b r₁ := by
  simp [getzlerDom_def, hr₁]

theorem mem_getzlerDom_smul_right {n : ℕ} {p : M}
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)) {r₁ : ℝ} {u : ℝ} {x : Fin n → ℝ}
    (hq : (u, x) ∈ getzlerDom b r₁) {s : ℝ} (hs : s ∈ Set.uIcc (0 : ℝ) 1) :
    (u, s • x) ∈ getzlerDom b r₁ := by
  have hs01 : 0 ≤ s ∧ s ≤ 1 := by simpa [Set.uIcc_of_le zero_le_one] using hs
  simp only [getzlerDom_def, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right] at hq ⊢
  rw [smul_comm, coordVec_smul, norm_smul, Real.norm_of_nonneg hs01.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs01.2).trans_lt hq

/-- **Smooth Getzler rescaling predicate**: `f` has Getzler symbol `S` at weight `w` on the normal
ball `B(0, r₁)` if for every left-Clifford index `I` there is a smooth function `g_I` on
`getzlerDom b r₁` satisfying `u^w • cliffordRightPart n I (f (coordVec b (u • x))) = u^|I| • g_I`
and `g_I(0, x) = S I x`. -/
def HasGetzlerSymbol {n : ℕ} {p : M} (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    (r₁ : ℝ) (w : ℕ)
    (f : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n))
    (S : Finset (Fin n) → (Fin n → ℝ) → (ExteriorSpace n →L[ℝ] ExteriorSpace n)) : Prop :=
  ∀ I : Finset (Fin n),
    ∃ g : ℝ × (Fin n → ℝ) → (ExteriorSpace n →L[ℝ] ExteriorSpace n),
      ContDiffOn ℝ ∞ g (getzlerDom b r₁) ∧
      (∀ u x, (u, x) ∈ getzlerDom b r₁ →
        (u ^ w) • cliffordRightPart n I (f (coordVec b (u • x))).toLinearMap =
          (u ^ I.card) • g (u, x)) ∧
      (∀ x, g (0, x) = S I x)

theorem hasGetzlerSymbol_iff {n : ℕ} {p : M} (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    (r₁ : ℝ) (w : ℕ)
    (f : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n))
    (S : Finset (Fin n) → (Fin n → ℝ) → (ExteriorSpace n →L[ℝ] ExteriorSpace n)) :
    HasGetzlerSymbol b r₁ w f S ↔
      ∀ I : Finset (Fin n),
        ∃ g : ℝ × (Fin n → ℝ) → (ExteriorSpace n →L[ℝ] ExteriorSpace n),
          ContDiffOn ℝ ∞ g (getzlerDom b r₁) ∧
          (∀ u x, (u, x) ∈ getzlerDom b r₁ →
            (u ^ w) • cliffordRightPart n I (f (coordVec b (u • x))).toLinearMap =
              (u ^ I.card) • g (u, x)) ∧
          (∀ x, g (0, x) = S I x) := by rfl

theorem hasGetzlerSymbol_zero {n : ℕ} {p : M}
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)) (r₁ : ℝ) (w : ℕ) :
    HasGetzlerSymbol b r₁ w (fun _ ↦ 0) (fun _ _ ↦ 0) :=
  fun _ ↦ ⟨fun _ ↦ 0, contDiffOn_const, fun _ _ _ ↦ by simp, fun _ ↦ rfl⟩

theorem hasGetzlerSymbol_one {n : ℕ} {p : M}
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)) (r₁ : ℝ) :
    HasGetzlerSymbol b r₁ 0 (fun _ ↦ 1) (fun I _ ↦ if I = ∅ then 1 else 0) := by
  intro I
  refine ⟨fun _ ↦ if I = ∅ then 1 else 0, contDiffOn_const, fun u x _ ↦ ?_, fun _ ↦ rfl⟩
  rw [pow_zero, one_smul]
  change cliffordRightPart n I (1 : Module.End ℝ (ExteriorSpace n)) = _
  rw [cliffordRightPart_one]
  split_ifs with hI
  · subst hI; simp
  · simp

theorem hasGetzlerSymbol_add {n : ℕ} {p : M}
    {b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)} {r₁ : ℝ} {w : ℕ}
    {f₁ f₂ : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    {S₁ S₂ : Finset (Fin n) → (Fin n → ℝ) → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    (h₁ : HasGetzlerSymbol b r₁ w f₁ S₁) (h₂ : HasGetzlerSymbol b r₁ w f₂ S₂) :
    HasGetzlerSymbol b r₁ w (fun v ↦ f₁ v + f₂ v) (fun I x ↦ S₁ I x + S₂ I x) := by
  intro I
  obtain ⟨g₁, hg₁, heq₁, h0₁⟩ := h₁ I
  obtain ⟨g₂, hg₂, heq₂, h0₂⟩ := h₂ I
  refine ⟨fun q ↦ g₁ q + g₂ q, hg₁.add hg₂, fun u x hq ↦ ?_,
    fun x ↦ by dsimp only; rw [h0₁, h0₂]⟩
  dsimp only
  rw [ContinuousLinearMap.toLinearMap_add, map_add, smul_add, smul_add, heq₁ u x hq, heq₂ u x hq]

theorem hasGetzlerSymbol_neg {n : ℕ} {p : M}
    {b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)} {r₁ : ℝ} {w : ℕ}
    {f : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    {S : Finset (Fin n) → (Fin n → ℝ) → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    (hf : HasGetzlerSymbol b r₁ w f S) :
    HasGetzlerSymbol b r₁ w (fun v ↦ -f v) (fun I x ↦ -S I x) := by
  intro I
  obtain ⟨g, hg, heq, h0⟩ := hf I
  refine ⟨fun q ↦ -g q, hg.neg, fun u x hq ↦ ?_, fun x ↦ by dsimp only; rw [h0]⟩
  dsimp only
  rw [ContinuousLinearMap.toLinearMap_neg, map_neg, smul_neg, smul_neg, heq u x hq]

theorem hasGetzlerSymbol_sub {n : ℕ} {p : M}
    {b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)} {r₁ : ℝ} {w : ℕ}
    {f₁ f₂ : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    {S₁ S₂ : Finset (Fin n) → (Fin n → ℝ) → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    (h₁ : HasGetzlerSymbol b r₁ w f₁ S₁) (h₂ : HasGetzlerSymbol b r₁ w f₂ S₂) :
    HasGetzlerSymbol b r₁ w (fun v ↦ f₁ v - f₂ v) (fun I x ↦ S₁ I x - S₂ I x) := by
  simpa only [sub_eq_add_neg] using hasGetzlerSymbol_add h₁ (hasGetzlerSymbol_neg h₂)

theorem hasGetzlerSymbol_const_smul {n : ℕ} {p : M}
    {b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)} {r₁ : ℝ} {w : ℕ} (c : ℝ)
    {f : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    {S : Finset (Fin n) → (Fin n → ℝ) → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    (hf : HasGetzlerSymbol b r₁ w f S) :
    HasGetzlerSymbol b r₁ w (fun v ↦ c • f v) (fun I x ↦ c • S I x) := by
  intro I
  obtain ⟨g, hg, heq, h0⟩ := hf I
  refine ⟨fun q ↦ c • g q, (contDiffOn_const (c := c)).smul hg, fun u x hq ↦ ?_,
    fun x ↦ by dsimp only; rw [h0]⟩
  dsimp only
  rw [ContinuousLinearMap.toLinearMap_smul, map_smul, smul_comm, heq u x hq, smul_comm]

theorem hasGetzlerSymbol_sum {n : ℕ} {p : M} {ι : Type*} (s : Finset ι)
    {b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)} {r₁ : ℝ} {w : ℕ}
    {f : ι → TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    {S : ι → Finset (Fin n) → (Fin n → ℝ) → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    (hf : ∀ a ∈ s, HasGetzlerSymbol b r₁ w (f a) (S a)) :
    HasGetzlerSymbol b r₁ w (fun v ↦ ∑ a ∈ s, f a v)
      (fun I x ↦ ∑ a ∈ s, S a I x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using hasGetzlerSymbol_zero b r₁ w
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact hasGetzlerSymbol_add (hf a (mem_cons_self a s))
      (ih fun c hc ↦ hf c (mem_cons_of_mem hc))

theorem hasGetzlerSymbol_congr_symbol {n : ℕ} {p : M}
    {b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)} {r₁ : ℝ} {w : ℕ}
    {f : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    {S₁ S₂ : Finset (Fin n) → (Fin n → ℝ) → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    (hf : HasGetzlerSymbol b r₁ w f S₁) (hS : ∀ I x, S₁ I x = S₂ I x) :
    HasGetzlerSymbol b r₁ w f S₂ := by
  intro I
  obtain ⟨g, hg, heq, h0⟩ := hf I
  exact ⟨g, hg, heq, fun x ↦ (h0 x).trans (hS I x)⟩

theorem hasGetzlerSymbol_congr_fun {n : ℕ} {p : M}
    {b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)} {r₁ : ℝ} {w : ℕ}
    {f₁ f₂ : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    {S : Finset (Fin n) → (Fin n → ℝ) → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    (hf : HasGetzlerSymbol b r₁ w f₁ S)
    (hfeq : ∀ v ∈ Metric.ball (0 : TangentSpace I p) r₁, f₁ v = f₂ v) :
    HasGetzlerSymbol b r₁ w f₂ S := by
  intro I
  obtain ⟨g, hg, heq, h0⟩ := hf I
  exact ⟨g, hg, fun u x hq ↦ by rw [← hfeq _ hq]; exact heq u x hq, h0⟩

/-- Raising the Getzler weight by `d ≥ 1` sends the symbol to `0`. -/
theorem hasGetzlerSymbol_bump {n : ℕ} {p : M}
    {b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)} {r₁ : ℝ} {w d : ℕ} (hd : 1 ≤ d)
    {f : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    {S : Finset (Fin n) → (Fin n → ℝ) → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    (hf : HasGetzlerSymbol b r₁ w f S) :
    HasGetzlerSymbol b r₁ (w + d) f (fun _ _ ↦ 0) := by
  intro I
  obtain ⟨g, hg, heq, _⟩ := hf I
  refine ⟨fun q ↦ (q.1 ^ d) • g q, (contDiffOn_fst.pow d).smul hg,
    fun u x hq ↦ ?_, fun x ↦ ?_⟩
  · rw [pow_add, mul_comm (u ^ w), mul_smul, heq u x hq, smul_comm]
  · simp [zero_pow (by omega : d ≠ 0)]

/-- Multiplying by a smooth scalar function `a` on `B(0, r₁)` scales the Getzler symbol by
`a 0`. -/
theorem hasGetzlerSymbol_mul_scalar {n : ℕ} {p : M}
    {b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)} {r₁ : ℝ} {w : ℕ}
    {a : TangentSpace I p → ℝ} (ha : ContDiffOn ℝ ∞ a (Metric.ball 0 r₁))
    {f : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    {S : Finset (Fin n) → (Fin n → ℝ) → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    (hf : HasGetzlerSymbol b r₁ w f S) :
    HasGetzlerSymbol b r₁ w (fun v ↦ a v • f v) (fun I x ↦ a 0 • S I x) := by
  intro I
  obtain ⟨g, hg, heq, h0⟩ := hf I
  have ha_comp : ContDiffOn ℝ ∞
      (fun q : ℝ × (Fin n → ℝ) ↦ a (coordVec b (q.1 • q.2))) (getzlerDom b r₁) :=
    ha.comp ((contDiff_coordVec b).comp (contDiff_fst.smul contDiff_snd)).contDiffOn
      (fun _ hq ↦ hq)
  refine ⟨fun q ↦ a (coordVec b (q.1 • q.2)) • g q, ha_comp.smul hg,
    fun u x hq ↦ ?_, fun x ↦ ?_⟩
  · dsimp only
    rw [ContinuousLinearMap.toLinearMap_smul, map_smul, smul_comm, heq u x hq, smul_comm]
  · simp [h0]

/-- Single left-Clifford generator `cliffL i` raises Getzler weight by `1` and acts on the symbol
as exterior left multiplication `extSymMul i`. -/
theorem hasGetzlerSymbol_cliffL_mul {n : ℕ} {p : M}
    {b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)} {r₁ : ℝ} {w : ℕ} (i : Fin n)
    {f : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    {S : Finset (Fin n) → (Fin n → ℝ) → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    (hf : HasGetzlerSymbol b r₁ w f S) :
    HasGetzlerSymbol b r₁ (w + 1)
      (fun v ↦ LinearMap.toContinuousLinearMap (cliffL i) * f v) (extSymMul i S) := by
  intro I
  by_cases hi : i ∈ I
  · obtain ⟨g, hg, heq, h0⟩ := hf (I.erase i)
    refine ⟨fun q ↦ signLt i I • g q, (contDiffOn_const (c := signLt i I)).smul hg,
      fun u x hq ↦ ?_, fun x ↦ ?_⟩
    · have hcard : (I.erase i).card + 1 = I.card := by
        rw [card_erase_of_mem hi]; exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i, hi⟩)
      change (u ^ (w + 1)) •
        cliffordRightPart n I (cliffL i * (f (coordVec b (u • x))).toLinearMap) = _
      rw [cliffordRightPart_cliffL_mul]
      simp only [hi, ↓reduceIte]
      rw [smul_comm, pow_succ, mul_comm (u ^ w), mul_smul, heq u x hq,
        smul_smul, smul_smul, smul_smul]
      congr 1
      rw [← hcard, pow_succ]
      ring
    · simp [extSymMul_def, hi, h0]
  · obtain ⟨g, hg, heq, _⟩ := hf (insert i I)
    refine ⟨fun q ↦ ((-signLt i I) * q.1 ^ 2) • g q,
      ((contDiffOn_const (c := -signLt i I)).mul (contDiffOn_fst.pow 2)).smul hg,
      fun u x hq ↦ ?_, fun x ↦ ?_⟩
    · have hcard : (insert i I).card = I.card + 1 := Finset.card_insert_of_notMem hi
      change (u ^ (w + 1)) •
        cliffordRightPart n I (cliffL i * (f (coordVec b (u • x))).toLinearMap) = _
      rw [cliffordRightPart_cliffL_mul]
      simp only [hi, ↓reduceIte]
      rw [smul_comm, pow_succ, mul_comm (u ^ w), mul_smul, heq u x hq, hcard, smul_smul,
        smul_smul, smul_smul]
      congr 1; rw [pow_succ]; ring
    · simp [extSymMul_def, hi]

/-- Quadratic right-Clifford generator `cliffR p * cliffR q` preserves Getzler weight `w`. -/
theorem hasGetzlerSymbol_cliffR_mul_cliffR_mul {n : ℕ} {p : M}
    {b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)} {r₁ : ℝ} {w : ℕ} (j₁ j₂ : Fin n)
    {f : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    {S : Finset (Fin n) → (Fin n → ℝ) → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    (hf : HasGetzlerSymbol b r₁ w f S) :
    HasGetzlerSymbol b r₁ w
      (fun v ↦ (LinearMap.toContinuousLinearMap (cliffR j₁) *
        LinearMap.toContinuousLinearMap (cliffR j₂)) * f v)
      (fun I x ↦ (LinearMap.toContinuousLinearMap (cliffR j₁) *
        LinearMap.toContinuousLinearMap (cliffR j₂)) * S I x) := by
  intro I
  obtain ⟨g, hg, heq, h0⟩ := hf I
  let A : ExteriorSpace n →L[ℝ] ExteriorSpace n :=
    LinearMap.toContinuousLinearMap (cliffR j₁) * LinearMap.toContinuousLinearMap (cliffR j₂)
  have hL : ContDiffOn ℝ ∞ (fun q ↦ A * g q) (getzlerDom b r₁) :=
    (ContinuousLinearMap.mul ℝ (ExteriorSpace n →L[ℝ] ExteriorSpace n) A).contDiff.comp_contDiffOn
      hg
  refine ⟨fun q ↦ A * g q, hL, fun u x hq ↦ ?_, fun x ↦ by dsimp only; rw [h0]⟩
  have hcl : ((A * f (coordVec b (u • x))).toLinearMap) =
      (cliffR j₁ * cliffR j₂) * (f (coordVec b (u • x))).toLinearMap := rfl
  rw [hcl, cliffordRightPart_cliffR_mul_cliffR_mul]
  change (u ^ w) • (A * cliffordRightPart n I (f (coordVec b (u • x))).toLinearMap) = _
  rw [← mul_smul_comm, heq u x hq, mul_smul_comm]

/-- Hadamard factorization on `getzlerDom b r₁`: a smooth scalar `a` on `B(0, r₁)` with
`a 0 = 0` satisfies `a (coordVec b (u • x)) = u * h (u, x)` for a smooth `h` with
`h (0, x) = fderiv ℝ a 0 (coordVec b x)`. -/
theorem exists_hadamard_getzlerDom {n : ℕ} {p : M}
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)) {r₁ : ℝ}
    {a : TangentSpace I p → ℝ} (ha : ContDiffOn ℝ ∞ a (Metric.ball 0 r₁))
    (ha0 : a 0 = 0) :
    ∃ h : ℝ × (Fin n → ℝ) → ℝ,
      ContDiffOn ℝ ∞ h (getzlerDom b r₁) ∧
      (∀ u x, (u, x) ∈ getzlerDom b r₁ → a (coordVec b (u • x)) = u * h (u, x)) ∧
      (∀ x, h (0, x) = fderiv ℝ a 0 (coordVec b x)) := by
  have hmem_smul : ∀ {u : ℝ} {x : Fin n → ℝ} {s : ℝ},
      (u, x) ∈ getzlerDom b r₁ → s ∈ Set.uIcc (0 : ℝ) 1 →
        s • coordVec b (u • x) ∈ Metric.ball (0 : TangentSpace I p) r₁ := by
    intro u x s hq hs
    have h1 := mem_getzlerDom_smul_right b hq hs
    rw [getzlerDom_def] at h1
    change coordVec b (u • (s • x)) ∈ Metric.ball (0 : TangentSpace I p) r₁ at h1
    rw [smul_comm, coordVec_smul] at h1
    exact h1
  let F : (ℝ × (Fin n → ℝ)) → ℝ → ℝ :=
    fun q s ↦ fderiv ℝ a (s • coordVec b (q.1 • q.2)) (coordVec b q.2)
  refine ⟨fun q ↦ ∫ s in (0 : ℝ)..1, F q s, ?_, ?_, ?_⟩
  · have hF_cd : ContDiffOn ℝ ∞ F.uncurry ((getzlerDom b r₁) ×ˢ Set.uIcc (0 : ℝ) 1) := by
      have hdf : ContDiffOn ℝ ∞ (fderiv ℝ a) (Metric.ball (0 : TangentSpace I p) r₁) :=
        ha.fderiv_of_isOpen Metric.isOpen_ball (by simp)
      have harg : ContDiffOn ℝ ∞
          (fun p' : (ℝ × (Fin n → ℝ)) × ℝ ↦ p'.2 • coordVec b (p'.1.1 • p'.1.2))
          ((getzlerDom b r₁) ×ˢ Set.uIcc (0 : ℝ) 1) :=
        contDiffOn_snd.smul
          ((contDiff_coordVec b).comp
            ((contDiff_fst.comp contDiff_fst).smul (contDiff_snd.comp contDiff_fst))).contDiffOn
      have hmaps : Set.MapsTo
          (fun p' : (ℝ × (Fin n → ℝ)) × ℝ ↦ p'.2 • coordVec b (p'.1.1 • p'.1.2))
          ((getzlerDom b r₁) ×ˢ Set.uIcc (0 : ℝ) 1) (Metric.ball 0 r₁) := by
        rintro ⟨⟨u, x⟩, s⟩ ⟨hq, hs⟩
        exact hmem_smul hq hs
      have hdir : ContDiffOn ℝ ∞
          (fun p' : (ℝ × (Fin n → ℝ)) × ℝ ↦ coordVec b p'.1.2)
          ((getzlerDom b r₁) ×ˢ Set.uIcc (0 : ℝ) 1) :=
        ((contDiff_coordVec b).comp (contDiff_snd.comp contDiff_fst)).contDiffOn
      exact (hdf.comp harg hmaps).clm_apply hdir
    exact hF_cd.parametric_intervalIntegral (isOpen_getzlerDom b r₁)
  · intro u x hq
    let φ : ℝ → ℝ := fun s ↦ a (s • coordVec b (u • x))
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (u * F (u, x) s) s := by
      intro s hs
      have hsm : s • coordVec b (u • x) ∈ Metric.ball (0 : TangentSpace I p) r₁ :=
        hmem_smul hq hs
      have hda : HasFDerivAt a (fderiv ℝ a (s • coordVec b (u • x)))
          (s • coordVec b (u • x)) :=
        ((ha.contDiffAt (Metric.isOpen_ball.mem_nhds hsm)).differentiableAt (by simp)).hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ ↦ t • coordVec b (u • x))
          (coordVec b (u • x)) s := by
        simpa using (hasDerivAt_id s).smul_const (coordVec b (u • x))
      have hc := hda.comp_hasDerivAt s hline
      refine hc.congr_deriv ?_
      simp only [F, coordVec_smul, map_smul, smul_eq_mul]
    have hcont : ContinuousOn (fun s ↦ u * F (u, x) s) (Set.uIcc (0 : ℝ) 1) := by
      have hdf : ContDiffOn ℝ ∞ (fderiv ℝ a) (Metric.ball (0 : TangentSpace I p) r₁) :=
        ha.fderiv_of_isOpen Metric.isOpen_ball (by simp)
      refine continuousOn_const.mul ?_
      exact ((hdf.continuousOn.comp (continuousOn_id.smul continuousOn_const)
        fun s hs ↦ hmem_smul hq hs).clm_apply continuousOn_const)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    rw [intervalIntegral.integral_const_mul] at hftc
    simpa [φ, ha0] using hftc.symm
  · intro x
    simp [F]

/-- Smooth scalar vanishing at `0` times `cliffL j₁ * cliffL j₂` raises Getzler weight by `1`
with symbol `(fderiv ℝ a 0 (coordVec b x)) • extSymMul j₁ (extSymMul j₂ S)`. -/
theorem hasGetzlerSymbol_hadamard_cliffL_mul_cliffL {n : ℕ} {p : M}
    {b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)} {r₁ : ℝ} {w : ℕ}
    {a : TangentSpace I p → ℝ} (ha : ContDiffOn ℝ ∞ a (Metric.ball 0 r₁)) (ha0 : a 0 = 0)
    (j₁ j₂ : Fin n)
    {f : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    {S : Finset (Fin n) → (Fin n → ℝ) → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    (hf : HasGetzlerSymbol b r₁ w f S) :
    HasGetzlerSymbol b r₁ (w + 1)
      (fun v ↦ a v • (LinearMap.toContinuousLinearMap (cliffL j₁) *
        LinearMap.toContinuousLinearMap (cliffL j₂) * f v))
      (fun I x ↦ fderiv ℝ a 0 (coordVec b x) • extSymMul j₁ (extSymMul j₂ S) I x) := by
  obtain ⟨h, hh_cd, hh_eq, hh_zero⟩ := exists_hadamard_getzlerDom b ha ha0
  have h2 := hasGetzlerSymbol_cliffL_mul j₁ (hasGetzlerSymbol_cliffL_mul j₂ hf)
  intro I
  obtain ⟨g, hg_cd, hg_eq, hg_zero⟩ := h2 I
  refine ⟨fun q ↦ h q • g q, hh_cd.smul hg_cd, fun u x hq ↦ ?_,
    fun x ↦ by dsimp only; rw [hh_zero, hg_zero]⟩
  have hpow : u ^ (w + 1) * u = u ^ (w + 1 + 1) := by ring
  dsimp only
  rw [hh_eq u x hq, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_smul, ← mul_assoc, hpow,
    mul_comm _ (h (u, x)), mul_smul]
  have heq := hg_eq u x hq
  simp only [mul_assoc] at heq ⊢
  rw [heq, smul_comm]

/-- Coordinate partial derivative `v ↦ fderiv ℝ f v (b a)` raises Getzler weight by `1` and acts
on the symbol by `∂_a`. -/
theorem hasGetzlerSymbol_fderiv_basis {n : ℕ} {p : M}
    {b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)} {r₁ : ℝ} (hr₁ : 0 < r₁)
    {w : ℕ} (a : Fin n)
    {f : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    (hf_cd : ContDiffOn ℝ ∞ f (Metric.ball 0 r₁))
    {S : Finset (Fin n) → (Fin n → ℝ) → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    (hf : HasGetzlerSymbol b r₁ w f S) :
    HasGetzlerSymbol b r₁ (w + 1)
      (fun v ↦ fderiv ℝ f v (b a))
      (fun I x ↦ fderiv ℝ (S I) x (Pi.single a 1)) := by
  intro I
  obtain ⟨g, hg_cd, hg_eq, hg_zero⟩ := hf I
  let dg : ℝ × (Fin n → ℝ) → (ExteriorSpace n →L[ℝ] ExteriorSpace n) :=
    fun q ↦ fderiv ℝ g q (0, Pi.single a 1)
  have hdg_cd : ContDiffOn ℝ ∞ dg (getzlerDom b r₁) :=
    (hg_cd.fderiv_of_isOpen (isOpen_getzlerDom b r₁) (by simp)).clm_apply contDiffOn_const
  let L : (ExteriorSpace n →L[ℝ] ExteriorSpace n) →L[ℝ]
      (ExteriorSpace n →L[ℝ] ExteriorSpace n) :=
    LinearMap.toContinuousLinearMap ((cliffordRightPart n I).comp
      (ContinuousLinearMap.coeLM ℝ : (ExteriorSpace n →L[ℝ] ExteriorSpace n) →ₗ[ℝ]
        Module.End ℝ (ExteriorSpace n)))
  refine ⟨dg, hdg_cd, fun u x hq ↦ ?_, fun x ↦ ?_⟩
  · let γ : ℝ → ℝ × (Fin n → ℝ) := fun t ↦ (u, x + t • Pi.single a 1)
    have hγ0 : HasDerivAt γ (0, Pi.single a 1) (0 : ℝ) := by
      have h1 : HasDerivAt (fun _ : ℝ ↦ u) (0 : ℝ) (0 : ℝ) := hasDerivAt_const (0 : ℝ) u
      have h2 : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single a 1) (Pi.single a 1) (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single a 1)).const_add x
      exact h1.prodMk h2
    have hdg0 : HasDerivAt (fun t : ℝ ↦ (u ^ I.card) • g (γ t))
        ((u ^ I.card) • dg (u, x)) (0 : ℝ) := by
      have hgd : HasFDerivAt g (fderiv ℝ g (u, x)) (γ (0 : ℝ)) := by
        simpa [γ] using
          ((hg_cd.contDiffAt ((isOpen_getzlerDom b r₁).mem_nhds hq)).differentiableAt
            (by simp)).hasFDerivAt
      exact (hgd.comp_hasDerivAt (0 : ℝ) hγ0).const_smul (u ^ I.card)
    have harg : HasDerivAt (fun t : ℝ ↦ coordVec b (u • (x + t • Pi.single a 1)))
        (u • b a) (0 : ℝ) := by
      have heq_fn : (fun t : ℝ ↦ coordVec b (u • (x + t • Pi.single a 1))) =
          fun t : ℝ ↦ coordVec b (u • x) + t • (u • b a) := by
        ext t
        rw [smul_add, coordVec_add, coordVec_smul, coordVec_smul, coordVec_smul,
          coordVec_single, smul_comm]
      rw [heq_fn]
      simpa using
        ((hasDerivAt_id (0 : ℝ)).smul_const (u • b a)).const_add (coordVec b (u • x))
    have hfd : HasFDerivAt f (fderiv ℝ f (coordVec b (u • x)))
        (coordVec b (u • (x + (0 : ℝ) • Pi.single a 1))) := by
      simpa using ((hf_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hq)).differentiableAt
        (by simp)).hasFDerivAt
    have hlhs : HasDerivAt
        (fun t : ℝ ↦ (u ^ w) • L (f (coordVec b (u • (x + t • Pi.single a 1)))))
        ((u ^ (w + 1)) • L (fderiv ℝ f (coordVec b (u • x)) (b a))) (0 : ℝ) := by
      have h1 := ((L.hasFDerivAt.comp _ hfd).comp_hasDerivAt (0 : ℝ) harg).const_smul (u ^ w)
      refine h1.congr_deriv ?_
      simp only [ContinuousLinearMap.comp_apply, map_smul, smul_smul, pow_succ]
    have hev : (fun t : ℝ ↦ (u ^ w) • L (f (coordVec b (u • (x + t • Pi.single a 1))))) =ᶠ[𝓝 0]
        (fun t : ℝ ↦ (u ^ I.card) • g (γ t)) := by
      have hopen : IsOpen {t : ℝ | γ t ∈ getzlerDom b r₁} :=
        (isOpen_getzlerDom b r₁).preimage (continuous_const.prodMk
          (continuous_const.add (continuous_id.smul continuous_const)))
      have h0mem : (0 : ℝ) ∈ {t : ℝ | γ t ∈ getzlerDom b r₁} := by simpa [γ] using hq
      filter_upwards [hopen.mem_nhds h0mem] with t ht
      exact hg_eq u (x + t • Pi.single a 1) ht
    exact hlhs.unique (hdg0.congr_of_eventuallyEq hev)
  · have hmem : ((0 : ℝ), x) ∈ getzlerDom b r₁ := mem_getzlerDom_zero_left b hr₁ x
    have hcomp : HasFDerivAt (fun y : Fin n → ℝ ↦ g (0, y))
        ((fderiv ℝ g (0, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ))) x := by
      have hg0 : HasFDerivAt g (fderiv ℝ g (0, x)) (0, x) :=
        ((hg_cd.contDiffAt ((isOpen_getzlerDom b r₁).mem_nhds hmem)).differentiableAt
          (by simp)).hasFDerivAt
      have hinr : HasFDerivAt (fun y : Fin n → ℝ ↦ ((0 : ℝ), y))
          (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)) x :=
        (hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x)
      exact hg0.comp x hinr
    have hfun : (fun y : Fin n → ℝ ↦ g (0, y)) = S I := funext hg_zero
    rw [hfun] at hcomp
    simpa [dg] using (congrArg (fun T : (Fin n → ℝ) →L[ℝ] _ ↦ T (Pi.single a 1))
      hcomp.fderiv).symm

/-- Directional derivative along a smooth frame vector field `W` with `W 0 = b a` raises Getzler
weight by `1` and acts on the symbol by `∂_a`. -/
theorem hasGetzlerSymbol_fderiv_frame {n : ℕ} {p : M}
    {b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)} {r₁ : ℝ} (hr₁ : 0 < r₁) {w : ℕ}
    (a : Fin n)
    {W : TangentSpace I p → TangentSpace I p}
    (hW_cd : ContDiffOn ℝ ∞ W (Metric.ball 0 r₁)) (hW0 : W 0 = b a)
    {f : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    (hf_cd : ContDiffOn ℝ ∞ f (Metric.ball 0 r₁))
    {S : Finset (Fin n) → (Fin n → ℝ) → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    (hf : HasGetzlerSymbol b r₁ w f S) :
    HasGetzlerSymbol b r₁ (w + 1)
      (fun v ↦ fderiv ℝ f v (W v))
      (fun I x ↦ fderiv ℝ (S I) x (Pi.single a 1)) := by
  have hdecomp : ∀ v : TangentSpace I p,
      fderiv ℝ f v (W v) =
        fderiv ℝ f v (b a) +
          ∑ c : Fin n, ⟪b c, W v - b a⟫ • fderiv ℝ f v (b c) := by
    intro v
    have hW_eq : W v = b a + ∑ c : Fin n, ⟪b c, W v - b a⟫ • b c := by
      have hsum := b.sum_repr' (W v - b a)
      rw [hsum, add_sub_cancel]
    conv_lhs => rw [hW_eq]
    rw [map_add, map_sum]
    simp_rw [map_smul]
  have hmain := hasGetzlerSymbol_fderiv_basis hr₁ a hf_cd hf
  have hrem : HasGetzlerSymbol b r₁ (w + 1)
      (fun v ↦ ∑ c : Fin n, ⟪b c, W v - b a⟫ • fderiv ℝ f v (b c))
      (fun _ _ ↦ 0) := by
    have hsum := hasGetzlerSymbol_sum Finset.univ fun c _ ↦ by
      have hc_cd : ContDiffOn ℝ ∞ (fun v ↦ ⟪b c, W v - b a⟫) (Metric.ball 0 r₁) :=
        contDiffOn_const.inner ℝ (hW_cd.sub contDiffOn_const)
      exact hasGetzlerSymbol_mul_scalar hc_cd (hasGetzlerSymbol_fderiv_basis hr₁ c hf_cd hf)
    refine hasGetzlerSymbol_congr_symbol hsum fun I x ↦ ?_
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    simp [hW0]
  refine hasGetzlerSymbol_congr_fun
    (hasGetzlerSymbol_congr_symbol (hasGetzlerSymbol_add hmain hrem) fun I x ↦ add_zero _)
    fun v _ ↦ (hdecomp v).symm

/-- Evaluation of `HasGetzlerSymbol` at `x = 0` and top left-Clifford index `I = univ`:
for `w < n`, `cliffordRightPart n univ (f 0) = 0`. -/
theorem hasGetzlerSymbol_cliffordRightPart_univ_zero_of_lt {n : ℕ} {p : M}
    {b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)} {r₁ : ℝ} (hr₁ : 0 < r₁) {w : ℕ}
    (hw : w < n)
    {f : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    {S : Finset (Fin n) → (Fin n → ℝ) → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    (hf : HasGetzlerSymbol b r₁ w f S) :
    cliffordRightPart n Finset.univ (f 0).toLinearMap = 0 := by
  obtain ⟨g, hg_cd, hg_eq, _⟩ := hf Finset.univ
  have hcont : ContinuousAt (fun u : ℝ ↦ (u ^ (n - w)) • g (u, 0)) 0 := by
    have hg0 : ContinuousAt (fun u : ℝ ↦ g (u, 0)) 0 :=
      (hg_cd.contDiffAt ((isOpen_getzlerDom b r₁).mem_nhds
        (mem_getzlerDom_zero_right b hr₁ 0))).continuousAt.comp
        (f := fun u : ℝ ↦ (u, (0 : Fin n → ℝ)))
        ((continuous_id (X := ℝ)).prodMk continuous_const).continuousAt
    exact (continuous_id.pow (n - w)).continuousAt.smul hg0
  have hev : (fun u : ℝ ↦ (u ^ (n - w)) • g (u, 0)) =ᶠ[𝓝[≠] (0 : ℝ)]
      fun _ ↦ cliffordRightPart n Finset.univ (f 0).toLinearMap := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have h1 := hg_eq u 0 (mem_getzlerDom_zero_right b hr₁ u)
    simp only [smul_zero, coordVec_zero, card_univ, Fintype.card_fin] at h1
    have hne : u ^ w ≠ 0 := pow_ne_zero w hu
    have hsplit : u ^ n = u ^ w * u ^ (n - w) := by
      rw [← pow_add, Nat.add_sub_of_le hw.le]
    rw [hsplit, mul_smul] at h1
    exact (smul_right_injective _ hne h1).symm
  have ht1 : Tendsto (fun u : ℝ ↦ (u ^ (n - w)) • g (u, 0)) (𝓝[≠] 0) (𝓝 0) := by
    simpa [zero_pow (by omega : n - w ≠ 0)] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun u : ℝ ↦ (u ^ (n - w)) • g (u, 0)) (𝓝[≠] 0)
      (𝓝 (cliffordRightPart n Finset.univ (f 0).toLinearMap)) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact tendsto_nhds_unique ht2 ht1

/-- Evaluation of `HasGetzlerSymbol` at `x = 0` and top left-Clifford index `I = univ`:
for `w = n`, `cliffordRightPart n univ (f 0) = S univ 0`. -/
theorem hasGetzlerSymbol_cliffordRightPart_univ_zero_of_eq {n : ℕ} {p : M}
    {b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)} {r₁ : ℝ} (hr₁ : 0 < r₁)
    {f : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    {S : Finset (Fin n) → (Fin n → ℝ) → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    (hf : HasGetzlerSymbol b r₁ n f S) :
    cliffordRightPart n Finset.univ (f 0).toLinearMap = S Finset.univ 0 := by
  obtain ⟨g, hg_cd, hg_eq, hg_zero⟩ := hf Finset.univ
  have hcont : ContinuousAt (fun u : ℝ ↦ g (u, 0)) 0 :=
    (hg_cd.contDiffAt ((isOpen_getzlerDom b r₁).mem_nhds
      (mem_getzlerDom_zero_right b hr₁ 0))).continuousAt.comp
      (f := fun u : ℝ ↦ (u, (0 : Fin n → ℝ)))
      ((continuous_id (X := ℝ)).prodMk continuous_const).continuousAt
  have hev : (fun u : ℝ ↦ g (u, 0)) =ᶠ[𝓝[≠] (0 : ℝ)]
      fun _ ↦ cliffordRightPart n Finset.univ (f 0).toLinearMap := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have h1 := hg_eq u 0 (mem_getzlerDom_zero_right b hr₁ u)
    simp only [smul_zero, coordVec_zero, card_univ, Fintype.card_fin] at h1
    exact (smul_right_injective _ (pow_ne_zero n hu) h1).symm
  have ht1 : Tendsto (fun u : ℝ ↦ g (u, 0)) (𝓝[≠] 0) (𝓝 (S Finset.univ 0)) := by
    simpa [hg_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun u : ℝ ↦ g (u, 0)) (𝓝[≠] 0)
      (𝓝 (cliffordRightPart n Finset.univ (f 0).toLinearMap)) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact tendsto_nhds_unique ht2 ht1

end GetzlerRescalingCalculus


end TauCeti

end
