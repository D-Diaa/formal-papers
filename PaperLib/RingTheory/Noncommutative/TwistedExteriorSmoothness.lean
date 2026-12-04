module

public import PaperLib.RingTheory.Noncommutative.DifferentialSmoothness
public import PaperLib.RingTheory.Noncommutative.TwistedExteriorCalculus
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Smoothness of Twisted Exterior Differential Calculi and Polynomial Algebras

Building on `PaperLib.RingTheory.Noncommutative.TwistedExteriorCalculus` and
`PaperLib.RingTheory.Noncommutative.DifferentialSmoothness`, this module proves that every
`m`-generator twisted exterior algebra `TwistedExteriorForm data` admitting dual coordinate
elements is a connected, integrable `m`-dimensional differential calculus with volume form
`dx_0 ∧ ⋯ ∧ dx_{m-1}` and thus witnesses `IsDifferentiallySmooth k A` whenever `A` is affine of
Gelfand–Kirillov dimension `m` and `ker (d ∘ ι) = range (algebraMap k A)`.

As canonical commutative applications, we prove that multivariate polynomial algebras
`MvPolynomial (Fin n) k` over any characteristic-zero field `k` (and `MvPolynomial (Fin 0) k`
over any field `k`) are differentially smooth, while `(ZMod 2)[X]` fails to be differentially
smooth over `ZMod 2`.

## Main declarations

- `DifferentialCalculus.TwistedExteriorForm.isDifferentialCalculus`,
  `DifferentialCalculus.TwistedExteriorForm.hasDimension`,
  `DifferentialCalculus.TwistedExteriorForm.volumeForm`,
  `DifferentialCalculus.TwistedExteriorForm.isVolumeForm`,
  `DifferentialCalculus.TwistedExteriorForm.isConnected_iff`,
  `DifferentialCalculus.TwistedExteriorForm.isIntegrable`,
  `DifferentialCalculus.TwistedExteriorForm.isDifferentiallySmooth`.
- `DifferentialCalculus.isDifferentiallySmooth_mvPolynomial`,
  `DifferentialCalculus.isDifferentiallySmooth_mvPolynomial_zero`,
  `DifferentialCalculus.not_isDifferentiallySmooth_polynomial_zmod_two`.
-/

public section

namespace DifferentialCalculus

universe u v

namespace TwistedExteriorForm

section CalculusAndVolumeForm

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A] {m : ℕ}

private lemma dx_mul_basisForm_of_lt {data : TwistedMultiDerivation k A m} {r : Fin m}
    {I : Finset (Fin m)} (hlt : ∀ j ∈ I, r < j) :
    dx data r * basisForm data I 1 = basisForm data (insert r I) 1 := by
  have hrI : r ∉ I := fun h ↦ lt_irrefl r (hlt r h)
  have hd : Disjoint ({r} : Finset (Fin m)) I := Finset.disjoint_singleton_left.mpr hrI
  have hw : wedgeCoeff data {r} I = 1 :=
    wedgeCoeff_eq_one_of_lt data fun i hi j hj ↦ (Finset.mem_singleton.mp hi) ▸ hlt j hj
  rw [dx_apply, basisForm_mul_basisForm, ite_eq_left_iff.mpr (fun h ↦ absurd hd h), hw,
    one_smul, Finset.singleton_union, map_one, one_mul]

private lemma basisForm_one_eq_word {data : TwistedMultiDerivation k A m} (c : Fin m → A)
    (hc : ∀ r j : Fin m, data.partialDeriv j (c r) = if j = r then 1 else 0) :
    ∀ (p : ℕ) (I : Finset (Fin m)), I.card = p →
      ∃ b : Fin p → A,
        (List.ofFn fun t : Fin p ↦ dLinearMap data (iota data (b t))).prod =
          basisForm data I 1
  | 0, I, hI => by
    rw [Finset.card_eq_zero] at hI
    subst hI
    exact ⟨Fin.elim0, by
      simp only [List.ofFn_zero, List.prod_nil]
      ext J
      rw [one_coeff, basisForm_coeff]⟩
  | p + 1, I, hI => by
    have hne : I.Nonempty := Finset.card_pos.mp (by omega)
    let r : Fin m := I.min' hne
    let I' : Finset (Fin m) := I.erase r
    have hrI : r ∈ I := Finset.min'_mem I hne
    have hcard_erase : I'.card + 1 = I.card := Finset.card_erase_add_one hrI
    have hcard' : I'.card = p := by omega
    obtain ⟨b', hb'⟩ := basisForm_one_eq_word c hc p I' hcard'
    refine ⟨Fin.cons (c r) b', ?_⟩
    rw [List.ofFn_succ, List.prod_cons]
    have hdcr : dLinearMap data (iota data (c r)) = dx data r := by
      rw [dLinearMap_iota]
      rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r) (fun j _ hjr ↦ by
        rw [hc r j, ite_eq_right_iff.mpr (fun h ↦ absurd h hjr), map_zero, mul_zero])]
      rw [hc r r, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), map_one, mul_one]
    have hsub : (List.ofFn fun t : Fin p ↦
        dLinearMap data (iota data ((Fin.cons (α := fun _ ↦ A) (c r) b') t.succ))).prod =
        basisForm data I' 1 := by
      simpa only [Fin.cons_succ] using hb'
    rw [Fin.cons_zero, hdcr, hsub]
    have hlt : ∀ j ∈ I', r < j := fun j hj ↦ by
      have hjne : r ≠ j := (Finset.mem_erase.mp hj).1.symm
      exact lt_of_le_of_ne (Finset.min'_le I j (Finset.mem_erase.mp hj).2) hjne
    rw [dx_mul_basisForm_of_lt hlt, Finset.insert_erase hrI]

/-- A twisted multi-derivation `data` admitting coordinate elements `c_r` with
`∂_j(c_r) = δ_{j,r}` induces a `DifferentialCalculus.IsDifferentialCalculus` on
`TwistedExteriorForm data`. -/
theorem isDifferentialCalculus (data : TwistedMultiDerivation k A m)
    (hgen : ∀ r : Fin m, ∃ c : A, ∀ j : Fin m, data.partialDeriv j c = if j = r then 1 else 0) :
    IsDifferentialCalculus (iota data) (grade data) (dLinearMap data) where
  toIsDGAlgebra := isDGAlgebra data
  neg_eq_bot p hp := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    ext I
    exact (mem_grade_iff p x).mp hx I (by omega)
  ι_injective := iota_injective data
  range_ι_eq_degZero := by
    ext x
    simp only [Set.mem_range, SetLike.mem_coe, mem_grade_iff]
    constructor
    · rintro ⟨a, rfl⟩ I hI
      have hne : I ≠ ∅ := fun h ↦ hI (by subst h; rfl)
      simp [iota_apply, hne]
    · intro hx
      refine ⟨x.coeff ∅, ?_⟩
      ext I
      rw [iota_apply, basisForm_coeff]
      by_cases hI : I = ∅
      · subst hI; simp
      · have hne : (I.card : ℤ) ≠ 0 := by
          intro h
          exact hI (Finset.card_eq_zero.mp (by exact_mod_cast h))
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hI), hx I hne]
  dense n := by
    classical
    choose c hc using hgen
    apply le_antisymm
    · intro x hx
      rw [eq_sum_basisForm x]
      refine Submodule.sum_mem _ fun I _ ↦ ?_
      by_cases hIn : I.card = n
      · obtain ⟨b, hb⟩ := basisForm_one_eq_word c hc n I hIn
        have heq : basisForm data I (x.coeff I) =
            iota data ((twistAut data I).symm (x.coeff I)) *
              (List.ofFn fun t : Fin n ↦ dLinearMap data (iota data (b t))).prod := by
          rw [hb, iota_mul_basisForm, AlgEquiv.apply_symm_apply, mul_one]
        rw [heq, densitySubmodule_def]
        exact Submodule.subset_span ⟨(twistAut data I).symm (x.coeff I), b, rfl⟩
      · have hne : (I.card : ℤ) ≠ (n : ℤ) := by exact_mod_cast hIn
        rw [(mem_grade_iff (n : ℤ) x).mp hx I hne, basisForm_zero]
        exact Submodule.zero_mem _
    · rw [densitySubmodule_def, Submodule.span_le]
      rintro _ ⟨a, b, rfl⟩
      change iota data a * (List.ofFn fun t : Fin n ↦ dLinearMap data (iota data (b t))).prod ∈
        grade data (n : ℤ)
      have hι : iota data a ∈ grade data 0 := by
        rw [iota_apply]; exact basisForm_mem_grade ∅ a
      have hw : ∀ (p : ℕ) (f : Fin p → A),
          (List.ofFn fun t : Fin p ↦ dLinearMap data (iota data (f t))).prod ∈ grade data p := by
        intro p f
        induction p with
        | zero =>
          simp only [List.ofFn_zero, List.prod_nil, Nat.cast_zero]
          exact SetLike.one_mem_graded (grade data)
        | succ p ih =>
          rw [List.ofFn_succ, List.prod_cons]
          have hd0 : dLinearMap data (iota data (f 0)) ∈ grade data (0 + 1 : ℤ) := by
            refine dLinearMap_mem_grade ?_
            rw [iota_apply]
            exact basisForm_mem_grade ∅ (f 0)
          have htail : (List.ofFn fun t : Fin p ↦
              dLinearMap data (iota data (f t.succ))).prod ∈ grade data (p : ℤ) := ih _
          have hdeg : (↑(p + 1) : ℤ) = (0 + 1 : ℤ) + (p : ℤ) := by omega
          rw [hdeg]
          exact SetLike.mul_mem_graded hd0 htail
      simpa only [zero_add] using SetLike.mul_mem_graded hι (hw n b)

/-- Over any nontrivial ring `A`, `TwistedExteriorForm data` has dimension `m`. -/
theorem hasDimension [Nontrivial A] (data : TwistedMultiDerivation k A m) :
    HasDimension (grade data) m where
  ne_bot hbot := by
    have hmem : basisForm data (Finset.univ : Finset (Fin m)) (1 : A) ∈ grade data m := by
      simpa using basisForm_mem_grade (data := data) Finset.univ (1 : A)
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 := congrArg (fun x : TwistedExteriorForm data ↦ x.coeff Finset.univ) hmem
    simp only [basisForm_coeff, ↓reduceIte, zero_coeff] at h1
    exact one_ne_zero h1
  vanish p hp := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    ext I
    have hcard : I.card ≤ m := by simpa using Finset.card_le_univ I
    exact (mem_grade_iff p x).mp hx I (by omega)

/-- Canonical top-degree volume form `dx_0 ∧ ⋯ ∧ dx_{m-1}` in `TwistedExteriorForm data`. -/
def volumeForm (data : TwistedMultiDerivation k A m) : TwistedExteriorForm data :=
  basisForm data Finset.univ 1

theorem volumeForm_def (data : TwistedMultiDerivation k A m) :
    volumeForm data = basisForm data Finset.univ 1 := by
  rfl

@[simp]
theorem volumeForm_coeff (data : TwistedMultiDerivation k A m) (I : Finset (Fin m)) :
    (volumeForm data).coeff I = if I = Finset.univ then 1 else 0 := by
  rw [volumeForm_def, basisForm_coeff]

private lemma eq_univ_of_card_eq {I : Finset (Fin m)} (h : I.card = m) : I = Finset.univ :=
  Finset.eq_univ_of_card I (by simpa using h)

/-- `volumeForm data` is a volume form on `(iota data, grade data)`. -/
theorem isVolumeForm (data : TwistedMultiDerivation k A m) :
    IsVolumeForm (iota data) (grade data) m (volumeForm data) where
  mem := by simpa using basisForm_mem_grade (data := data) Finset.univ (1 : A)
  right_free η hη := by
    refine ⟨η.coeff Finset.univ, ?_, fun a ha ↦ ?_⟩
    · ext I
      by_cases hI : I = Finset.univ
      · subst hI
        rw [volumeForm_def, basisForm_mul_iota, one_mul, basisForm_coeff,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      · have hne : (I.card : ℤ) ≠ (m : ℤ) := fun hc ↦
          hI (eq_univ_of_card_eq (by exact_mod_cast hc))
        rw [volumeForm_def, basisForm_mul_iota, one_mul, basisForm_coeff,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hI), (mem_grade_iff (m : ℤ) η).mp hη I hne]
    · have hc := congrArg (fun x : TwistedExteriorForm data ↦ x.coeff Finset.univ) ha
      rw [volumeForm_def, basisForm_mul_iota, one_mul, basisForm_coeff,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hc
      exact hc.symm
  left_free η hη := by
    refine ⟨(twistAut data Finset.univ).symm (η.coeff Finset.univ), ?_, fun b hb ↦ ?_⟩
    · ext I
      by_cases hI : I = Finset.univ
      · subst hI
        rw [volumeForm_def, iota_mul_basisForm, AlgEquiv.apply_symm_apply, mul_one,
          basisForm_coeff, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      · have hne : (I.card : ℤ) ≠ (m : ℤ) := fun hc ↦
          hI (eq_univ_of_card_eq (by exact_mod_cast hc))
        rw [volumeForm_def, iota_mul_basisForm, AlgEquiv.apply_symm_apply, mul_one,
          basisForm_coeff, ite_eq_right_iff.mpr (fun h ↦ absurd h hI),
          (mem_grade_iff (m : ℤ) η).mp hη I hne]
    · have hc := congrArg (fun x : TwistedExteriorForm data ↦ x.coeff Finset.univ) hb
      rw [volumeForm_def, iota_mul_basisForm, mul_one, basisForm_coeff,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hc
      exact ((twistAut data Finset.univ).symm_apply_eq.mpr hc).symm

end CalculusAndVolumeForm

section ConnectednessAndIntegrability

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A] {m : ℕ}

private lemma partialDeriv_one_eq_zero (data : TwistedMultiDerivation k A m) (r : Fin m) :
    data.partialDeriv r 1 = 0 := by
  have h := data.partialDeriv_leibniz r 1 1
  have h1 : data.ν r 1 = 1 := map_one (data.ν r)
  rw [one_mul, mul_one, h1, one_mul] at h
  have h' : data.partialDeriv r 1 + 0 = data.partialDeriv r 1 + data.partialDeriv r 1 := by
    simpa using h
  exact (add_left_cancel h').symm

/-- Connectedness of `(iota data, dLinearMap data)` reduces to the joint kernel condition
`⋂_r ker (∂_r) ⊆ range (algebraMap k A)`. -/
theorem isConnected_iff (data : TwistedMultiDerivation k A m) :
    IsConnected (iota data) (dLinearMap data) ↔
      ∀ a : A, (∀ r : Fin m, data.partialDeriv r a = 0) → a ∈ Set.range (algebraMap k A) := by
  have hker : ∀ a : A, dLinearMap data (iota data a) = 0 ↔
      ∀ r : Fin m, data.partialDeriv r a = 0 := fun a ↦ by
    constructor
    · intro ha r
      have hc := congrArg (fun x : TwistedExteriorForm data ↦ x.coeff {r}) ha
      rw [dLinearMap_iota, finset_sum_coeff] at hc
      rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r) (fun s _ hsr ↦ by
        rw [dx_apply, basisForm_mul_iota, one_mul, basisForm_coeff,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.singleton_injective.ne hsr.symm))])] at hc
      simpa only [dx_apply, basisForm_mul_iota, one_mul, basisForm_coeff, ↓reduceIte,
        zero_coeff] using hc
    · intro ha
      rw [dLinearMap_iota]
      exact Finset.sum_eq_zero fun r _ ↦ by rw [ha r, map_zero, mul_zero]
  constructor
  · intro hc a ha
    exact (isConnected_def _ _).mp hc a |>.mp ((hker a).mpr ha)
  · intro hc
    rw [isConnected_def]
    intro a
    rw [hker a]
    refine ⟨hc a, ?_⟩
    rintro ⟨c, rfl⟩ r
    rw [Algebra.algebraMap_eq_smul_one, map_smul, partialDeriv_one_eq_zero, smul_zero]

private lemma nuVolume_eq_twistAut (data : TwistedMultiDerivation k A m)
    (hc : IsDifferentialCalculus (iota data) (grade data) (dLinearMap data)) :
    nuVolume hc (isVolumeForm data) = twistAut data Finset.univ := by
  ext a
  have h1 : iota data a * volumeForm data =
      volumeForm data * iota data (nuVolume hc (isVolumeForm data) a) :=
    ι_mul_omega_eq hc (isVolumeForm data) a
  have h2 : iota data a * volumeForm data =
      volumeForm data * iota data (twistAut data Finset.univ a) := by
    rw [volumeForm_def, iota_mul_basisForm, mul_one, basisForm_mul_iota, one_mul]
  have hmem : iota data a * volumeForm data ∈ grade data (m : ℤ) := by
    simpa only [zero_add] using
      SetLike.mul_mem_graded (ι_mem_degZero hc a) (isVolumeForm data).mem
  exact ((isVolumeForm data).right_free (iota data a * volumeForm data) hmem).unique h1 h2

private lemma sdiff_union_univ (I : Finset (Fin m)) : (Finset.univ \ I) ∪ I = Finset.univ := by
  ext t
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
  exact (Classical.em (t ∈ I)).symm

private lemma sdiff_sdiff_univ (I : Finset (Fin m)) : Finset.univ \ (Finset.univ \ I) = I := by
  ext t
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]

private lemma card_sdiff_univ (I : Finset (Fin m)) : (Finset.univ \ I).card = m - I.card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]

/-- Any differential calculus structure on `TwistedExteriorForm data` in dimension `m` is
integrable (with volume form `volumeForm data` and `Ω^p(A)` finitely generated projective on both
sides). -/
theorem isIntegrable [Nontrivial A] (data : TwistedMultiDerivation k A m)
    (hc : IsDifferentialCalculus (iota data) (grade data) (dLinearMap data)) :
    IsIntegrable hc m := by
  classical
  let hdim : HasDimension (grade data) m := hasDimension data
  let hω : IsVolumeForm (iota data) (grade data) m (volumeForm data) := isVolumeForm data
  let N : ℕ := Fintype.card (Finset (Fin m))
  let e : Finset (Fin m) ≃ Fin N := Fintype.equivFin (Finset (Fin m))
  let ωs : ∀ p : ℕ, Fin N → grade data p := fun p i ↦
    if h : (e.symm i).card = p then
      ⟨basisForm data (e.symm i) 1, h ▸ basisForm_mem_grade (e.symm i) 1⟩
    else 0
  let ωbars : ∀ p : ℕ, Fin N → grade data p := fun p i ↦
    let I := e.symm i
    if h : (Finset.univ \ I).card = p then
      ⟨(((wedgeCoeffUnit data (Finset.univ \ I) I)⁻¹ : kˣ) : k) •
          basisForm data (Finset.univ \ I) 1,
        h ▸ (grade data _).smul_mem _ (basisForm_mem_grade (Finset.univ \ I) 1)⟩
    else 0
  have hsum1 : ∀ (p : ℕ), 1 ≤ p → ∀ (_hpm : p < m), ∀ (x : grade data p),
      (∑ i : Fin N, (ωs p i).1 * iota data (piVolume hω ⟨(ωbars (m - p) i).1 * x.1, by
        have hdeg : (↑m : ℤ) = ↑(m - p) + ↑p := by omega
        rw [hdeg]
        exact SetLike.mul_mem_graded (ωbars (m - p) i).2 x.2⟩)) = x.1 := by
    intro p _ hpm x
    have hcoeff_sum : ∀ i : Fin N,
        piVolume hω ⟨(ωbars (m - p) i).1 * x.1, by
          have hdeg : (↑m : ℤ) = ↑(m - p) + ↑p := by omega
          rw [hdeg]
          exact SetLike.mul_mem_graded (ωbars (m - p) i).2 x.2⟩ =
          if (e.symm i).card = p then x.1.coeff (e.symm i) else 0 := by
      intro i
      let I := e.symm i
      have hcard_compl : (Finset.univ \ I).card = m - I.card := card_sdiff_univ I
      have hcard_le : I.card ≤ m := by simpa using Finset.card_le_univ I
      by_cases hIp : I.card = p
      · have hIc : (Finset.univ \ I).card = m - p := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hIp h)]
        refine piVolume_eq_of_eq hω ?_
        dsimp only
        have hbar : (ωbars (m - p) i).1 =
            (((wedgeCoeffUnit data (Finset.univ \ I) I)⁻¹ : kˣ) : k) •
              basisForm data (Finset.univ \ I) 1 :=
          congrArg Subtype.val (dite_eq_left hIc)
        rw [hbar]
        conv_lhs => rw [eq_sum_basisForm x.1]
        rw [Finset.mul_sum]
        have hterm : ∀ J ∈ (Finset.univ : Finset (Finset (Fin m))), J ≠ I →
            ((((wedgeCoeffUnit data (Finset.univ \ I) I)⁻¹ : kˣ) : k) •
              basisForm data (Finset.univ \ I) 1) * basisForm data J (x.1.coeff J) = 0 := by
          intro J _ hJI
          by_cases hJp : J.card = p
          · have hnd : ¬ Disjoint (Finset.univ \ I) J := fun hd ↦ hJI <| by
              have hsub : J ⊆ I := fun t ht ↦ by
                by_contra hnt
                exact Finset.disjoint_left.mp hd
                  (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, hnt⟩) ht
              exact Finset.eq_of_subset_of_card_le hsub (by omega)
            rw [Algebra.smul_mul_assoc, basisForm_mul_basisForm,
              ite_eq_right_iff.mpr (fun h ↦ absurd h hnd), smul_zero]
          · have hne : (J.card : ℤ) ≠ (p : ℤ) := by exact_mod_cast hJp
            rw [(mem_grade_iff (p : ℤ) x.1).mp x.2 J hne, basisForm_zero, mul_zero]
        rw [Finset.sum_eq_single_of_mem I (Finset.mem_univ I) hterm]
        have hdisj : Disjoint (Finset.univ \ I) I := disjoint_sdiff_self_left
        rw [Algebra.smul_mul_assoc, basisForm_mul_basisForm,
          ite_eq_left_iff.mpr (fun h ↦ absurd hdisj h), wedgeCoeff_of_disjoint data hdisj,
          smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul,
          sdiff_union_univ I, map_one, one_mul, volumeForm_def, basisForm_mul_iota, one_mul]
      · have hIc : (Finset.univ \ I).card ≠ m - p := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hIp)]
        have hbar0 : (ωbars (m - p) i).1 = 0 := congrArg Subtype.val (dite_eq_right hIc)
        refine piVolume_eq_of_eq hω ?_
        dsimp only
        rw [hbar0, zero_mul, map_zero, mul_zero]
    have hsummand : ∀ i : Fin N,
        (ωs p i).1 * iota data (piVolume hω ⟨(ωbars (m - p) i).1 * x.1, by
          have hdeg : (↑m : ℤ) = ↑(m - p) + ↑p := by omega
          rw [hdeg]
          exact SetLike.mul_mem_graded (ωbars (m - p) i).2 x.2⟩) =
          basisForm data (e.symm i) (x.1.coeff (e.symm i)) := by
      intro i
      rw [hcoeff_sum i]
      by_cases hIp : (e.symm i).card = p
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hIp h)]
        have hs : (ωs p i).1 = basisForm data (e.symm i) 1 :=
          congrArg Subtype.val (dite_eq_left hIp)
        rw [hs, basisForm_mul_iota, one_mul]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hIp), map_zero, mul_zero]
        have hne : ((e.symm i).card : ℤ) ≠ (p : ℤ) := by exact_mod_cast hIp
        rw [(mem_grade_iff (p : ℤ) x.1).mp x.2 (e.symm i) hne, basisForm_zero]
    rw [Finset.sum_congr rfl fun i _ ↦ hsummand i]
    conv_rhs => rw [eq_sum_basisForm x.1]
    exact Fintype.sum_equiv e.symm _ (fun I ↦ basisForm data I (x.1.coeff I)) (fun _ ↦ rfl)
  have hsum2 : ∀ (p : ℕ), 1 ≤ p → ∀ (_hpm : p < m), ∀ (x : grade data p),
      (∑ i : Fin N, iota data ((nuVolume hc hω).symm (piVolume hω ⟨x.1 * (ωs (m - p) i).1, by
        have hdeg : (↑m : ℤ) = ↑p + ↑(m - p) := by omega
        rw [hdeg]
        exact SetLike.mul_mem_graded x.2 (ωs (m - p) i).2⟩)) * (ωbars p i).1) = x.1 := by
    intro p _ hpm x
    have hnu := nuVolume_eq_twistAut data hc
    have hterm_eq : ∀ i : Fin N,
        iota data ((nuVolume hc hω).symm (piVolume hω ⟨x.1 * (ωs (m - p) i).1, by
          have hdeg : (↑m : ℤ) = ↑p + ↑(m - p) := by omega
          rw [hdeg]
          exact SetLike.mul_mem_graded x.2 (ωs (m - p) i).2⟩)) * (ωbars p i).1 =
          basisForm data (Finset.univ \ e.symm i) (x.1.coeff (Finset.univ \ e.symm i)) := by
      intro i
      let I := e.symm i
      let K := Finset.univ \ I
      have hcard_compl : K.card = m - I.card := card_sdiff_univ I
      have hcard_le : I.card ≤ m := by simpa using Finset.card_le_univ I
      by_cases hIc : I.card = m - p
      · have hKp : K.card = p := by omega
        have hs : (ωs (m - p) i).1 = basisForm data I 1 :=
          congrArg Subtype.val (dite_eq_left hIc)
        have hbar : (ωbars p i).1 =
            (((wedgeCoeffUnit data K I)⁻¹ : kˣ) : k) • basisForm data K 1 :=
          congrArg Subtype.val (dite_eq_left hKp)
        have hpi : piVolume hω ⟨x.1 * (ωs (m - p) i).1, by
            have hdeg : (↑m : ℤ) = ↑p + ↑(m - p) := by omega
            rw [hdeg]
            exact SetLike.mul_mem_graded x.2 (ωs (m - p) i).2⟩ =
            (wedgeCoeffUnit data K I : k) • twistAut data I (x.1.coeff K) := by
          refine piVolume_eq_of_eq hω ?_
          dsimp only
          rw [hs]
          conv_lhs => rw [eq_sum_basisForm x.1]
          rw [Finset.sum_mul]
          have hzero : ∀ J ∈ (Finset.univ : Finset (Finset (Fin m))), J ≠ K →
              basisForm data J (x.1.coeff J) * basisForm data I 1 = 0 := by
            intro J _ hJK
            by_cases hJp : J.card = p
            · have hnd : ¬ Disjoint J I := fun hd ↦ hJK <| by
                have hsub : J ⊆ K := fun t ht ↦
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, Finset.disjoint_left.mp hd ht⟩
                exact Finset.eq_of_subset_of_card_le hsub (by omega)
              rw [basisForm_mul_basisForm, ite_eq_right_iff.mpr (fun h ↦ absurd h hnd)]
            · have hne : (J.card : ℤ) ≠ (p : ℤ) := by exact_mod_cast hJp
              rw [(mem_grade_iff (p : ℤ) x.1).mp x.2 J hne, basisForm_zero, zero_mul]
          rw [Finset.sum_eq_single_of_mem K (Finset.mem_univ K) hzero]
          have hdisj : Disjoint K I := disjoint_sdiff_self_left
          rw [basisForm_mul_basisForm, ite_eq_left_iff.mpr (fun h ↦ absurd hdisj h),
            wedgeCoeff_of_disjoint data hdisj, sdiff_union_univ I, mul_one,
            volumeForm_def, map_smul, Algebra.mul_smul_comm, basisForm_mul_iota, one_mul]
        have hnu_inv : (nuVolume hc hω).symm (twistAut data I (x.1.coeff K)) =
            (twistAut data K).symm (x.1.coeff K) := by
          apply (nuVolume hc hω).injective
          rw [AlgEquiv.apply_symm_apply, hnu]
          have hdisj : Disjoint K I := disjoint_sdiff_self_left
          rw [← sdiff_union_univ I, twistAut_union data hdisj, AlgEquiv.apply_symm_apply]
        rw [hpi, map_smul, hnu_inv, map_smul, Algebra.smul_mul_assoc, hbar, Algebra.mul_smul_comm,
          smul_smul, mul_comm _ (((wedgeCoeffUnit data K I)⁻¹ : kˣ) : k), ← Units.val_mul,
          inv_mul_cancel, Units.val_one, one_smul, iota_mul_basisForm, AlgEquiv.apply_symm_apply,
          mul_one]
      · have hKp : K.card ≠ p := by omega
        have hbar0 : (ωbars p i).1 = 0 := congrArg Subtype.val (dite_eq_right hKp)
        have hne : (K.card : ℤ) ≠ (p : ℤ) := by exact_mod_cast hKp
        rw [hbar0, mul_zero, (mem_grade_iff (p : ℤ) x.1).mp x.2 K hne, basisForm_zero]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm_eq i]
    let complEquiv : Finset (Fin m) ≃ Finset (Fin m) :=
      { toFun := fun I ↦ Finset.univ \ I
        invFun := fun I ↦ Finset.univ \ I
        left_inv := sdiff_sdiff_univ
        right_inv := sdiff_sdiff_univ }
    have hsum_compl : (∑ i : Fin N,
          basisForm data (Finset.univ \ e.symm i) (x.1.coeff (Finset.univ \ e.symm i))) =
        ∑ I : Finset (Fin m), basisForm data (complEquiv I) (x.1.coeff (complEquiv I)) :=
      Fintype.sum_equiv e.symm _ (fun I ↦ basisForm data (complEquiv I) (x.1.coeff (complEquiv I)))
        (fun _ ↦ rfl)
    rw [hsum_compl]
    conv_rhs => rw [eq_sum_basisForm x.1]
    exact Fintype.sum_equiv complEquiv _ (fun K ↦ basisForm data K (x.1.coeff K)) (fun _ ↦ rfl)
  exact (integrable_of_dualFormPairs hc hdim hω ωs ωbars hsum1 hsum2).1

end ConnectednessAndIntegrability

/-- Master differential smoothness theorem for algebras admitting a rank-`m` twisted
multi-derivation whose partial derivatives detect scalar constants and distinguish `m`
coordinates. -/
theorem isDifferentiallySmooth {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
    [Nontrivial A] {m : ℕ} (data : TwistedMultiDerivation k A m)
    (hft : Algebra.FiniteType k A) (hgk : Algebra.gkDim k A = (m : EReal))
    (hgen : ∀ r : Fin m, ∃ c : A, ∀ j : Fin m, data.partialDeriv j c = if j = r then 1 else 0)
    (hconn : ∀ a : A, (∀ r : Fin m, data.partialDeriv r a = 0) → a ∈ Set.range (algebraMap k A)) :
    IsDifferentiallySmooth k A := by
  have hc := isDifferentialCalculus data hgen
  exact isDifferentiallySmooth_of_calculus hft hgk hc (hasDimension data)
    ((isConnected_iff data).mpr hconn) (isIntegrable data hc)

end TwistedExteriorForm

section PolynomialExamples

open MvPolynomial

private lemma skewQ_one_eq {k : Type u} [CommRing k] {n : ℕ} (i j : Fin n) :
    skewQ (fun _ _ : Fin n ↦ (1 : kˣ)) i j = 1 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [skewQ_lt _ hij]
  · rw [skewQ_self]
  · rw [skewQ_gt _ hji, inv_one]

/-- Over any characteristic-zero field `k`, the multivariate polynomial algebra
`MvPolynomial (Fin n) k` is differentially smooth. -/
theorem isDifferentiallySmooth_mvPolynomial (k : Type u) [Field k] [CharZero k] (n : ℕ) :
    IsDifferentiallySmooth k (MvPolynomial (Fin n) k) := by
  let data : TwistedMultiDerivation k (MvPolynomial (Fin n) k) n :=
    { ν := fun _ ↦ AlgEquiv.refl
      partialDeriv := fun r ↦ (MvPolynomial.pderiv (R := k) r).toLinearMap
      lam := fun _ _ ↦ 1
      ν_comm := fun _ _ _ ↦ rfl
      partialDeriv_leibniz := fun r a b ↦ by
        change MvPolynomial.pderiv r (a * b) =
          MvPolynomial.pderiv r a * b + a * MvPolynomial.pderiv r b
        exact MvPolynomial.pderiv_mul
      partialDeriv_ν := fun {i j} _ a ↦ by
        simp only [AlgEquiv.coe_refl, id_eq, skewQ_one_eq, Units.val_one, one_smul]
      partialDeriv_comm := fun {_ _} _ a ↦ by
        change MvPolynomial.pderiv _ (MvPolynomial.pderiv _ a) =
          (1 : kˣ) • MvPolynomial.pderiv _ (MvPolynomial.pderiv _ a)
        rw [one_smul, MvPolynomial.pderiv_comm] }
  refine TwistedExteriorForm.isDifferentiallySmooth data inferInstance
    (Algebra.gkDim_mvPolynomial_fin k n) ?_ ?_
  · intro r
    refine ⟨MvPolynomial.X r, fun j ↦ ?_⟩
    by_cases hj : j = r
    · subst hj
      simp [data]
    · simp [data, hj]
  · intro a ha
    have hcoeff : ∀ s : Fin n →₀ ℕ, s ≠ 0 → a.coeff s = 0 := by
      intro s hs
      obtain ⟨r, hr⟩ := Finsupp.support_nonempty_iff.mpr hs
      have hrs : 1 ≤ s r := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr))
      let s' : Fin n →₀ ℕ := s - Finsupp.single r 1
      have hs_eq : s' + Finsupp.single r 1 = s := by
        ext j
        by_cases hj : j = r
        · subst hj; simp [s', hrs]
        · simp [s', hj]
      have hpd := congrArg (fun p : MvPolynomial (Fin n) k ↦ p.coeff s') (ha r)
      change (MvPolynomial.pderiv r a).coeff s' = 0 at hpd
      rw [MvPolynomial.coeff_pderiv, hs_eq] at hpd
      have hnz : ((s' r : k) + 1) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero (s' r)
      exact (mul_eq_zero.mp hpd).resolve_right hnz
    refine ⟨a.coeff 0, ?_⟩
    ext s
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]
    split_ifs with hs
    · subst hs; rfl
    · exact (hcoeff s (Ne.symm hs)).symm

/-- Over any field `k`, `MvPolynomial (Fin 0) k` is differentially smooth of dimension `0`. -/
theorem isDifferentiallySmooth_mvPolynomial_zero (k : Type u) [Field k] :
    IsDifferentiallySmooth k (MvPolynomial (Fin 0) k) := by
  let data : TwistedMultiDerivation k (MvPolynomial (Fin 0) k) 0 :=
    { ν := Fin.elim0
      partialDeriv := Fin.elim0
      lam := Fin.elim0
      ν_comm := fun i ↦ Fin.elim0 i
      partialDeriv_leibniz := fun i ↦ Fin.elim0 i
      partialDeriv_ν := fun {i} ↦ Fin.elim0 i
      partialDeriv_comm := fun {i} ↦ Fin.elim0 i }
  refine TwistedExteriorForm.isDifferentiallySmooth data inferInstance
    (by simpa using Algebra.gkDim_mvPolynomial_fin k 0) (fun r ↦ Fin.elim0 r) ?_
  intro a _
  refine ⟨a.coeff 0, ?_⟩
  ext s
  have hs0 : s = 0 := Subsingleton.elim s 0
  subst hs0
  simp [MvPolynomial.algebraMap_eq]

/-- Over `ZMod 2`, the univariate polynomial ring `(ZMod 2)[X]` is not differentially smooth
because every Frobenius-compatible `ν`-derivation vanishes on either `X ^ 2` or `X ^ 2 + X`. -/
theorem not_isDifferentiallySmooth_polynomial_zmod_two :
    ¬ IsDifferentiallySmooth (ZMod 2) (Polynomial (ZMod 2)) := by
  rw [isDifferentiallySmooth_iff]
  rintro ⟨_, n, hgk, Ω, _, _, ι, 𝒜, _, d, hc, hdim, hconn, hint⟩
  rw [Algebra.gkDim_polynomial (ZMod 2)] at hgk
  have hn1 : n = 1 := by exact_mod_cast hgk.symm
  subst hn1
  rcases ((isIntegrable_tfae hc hdim).out 1 4).mp hint with ⟨ω, hω, _⟩
  let ν : Polynomial (ZMod 2) ≃ₐ[ZMod 2] Polynomial (ZMod 2) := nuVolume hc hω
  let δ : Polynomial (ZMod 2) → Polynomial (ZMod 2) := fun f ↦
    piVolume hω ⟨d (ι f), d_ι_mem_degOne hc f⟩
  have hδ_add : ∀ f g, δ (f + g) = δ f + δ g := fun f g ↦ by
    simp only [δ, map_add]
    exact piVolume_add hω ⟨d (ι f), d_ι_mem_degOne hc f⟩ ⟨d (ι g), d_ι_mem_degOne hc g⟩
  have hδ_C : ∀ c : ZMod 2, δ (Polynomial.C c) = 0 := fun c ↦ by
    refine piVolume_eq_of_eq hω ?_
    dsimp only
    have hc_eq : Polynomial.C c = algebraMap (ZMod 2) (Polynomial (ZMod 2)) c := rfl
    rw [hc_eq, AlgHom.commutes, hc.toIsDGAlgebra.map_algebraMap, map_zero, mul_zero]
  have hδ_leib : ∀ f g, δ (f * g) = δ f * g + ν f * δ g := fun f g ↦ by
    refine piVolume_eq_of_eq hω ?_
    dsimp only
    have hl := hc.toIsDGAlgebra.leibniz (ι_mem_degZero hc f) (ι g)
    simp only [Int.negOnePow_zero, one_smul] at hl
    rw [map_mul ι, hl, map_add, mul_add]
    have hm1 : d (ι f) * ι g = ω * (ι (δ f) * ι g) := by
      have h1 := mul_ι_piVolume hω ⟨d (ι f), d_ι_mem_degOne hc f⟩
      change ω * ι (δ f) = d (ι f) at h1
      rw [← h1, mul_assoc]
    have hm2 : ι f * d (ι g) = ω * (ι (ν f) * ι (δ g)) := by
      have h2 := mul_ι_piVolume hω ⟨d (ι g), d_ι_mem_degOne hc g⟩
      change ω * ι (δ g) = d (ι g) at h2
      rw [← h2, ← mul_assoc, ι_mul_omega_eq hc hω f, mul_assoc]
    rw [hm1, hm2, ← map_mul ι, ← map_mul ι]
  have hdeg_inv : (ν Polynomial.X).natDegree = 1 := by
    have hmul : (ν Polynomial.X).natDegree * (ν.symm Polynomial.X).natDegree = 1 := by
      by_contra hne
      have hcomp_eq : (ν Polynomial.X).comp (ν.symm Polynomial.X) = Polynomial.X := by
        have hmap : ∀ r : Polynomial (ZMod 2), ν.symm r = r.comp (ν.symm Polynomial.X) := by
          intro r
          induction r using Polynomial.induction_on' with
          | add a b ha hb => rw [map_add, Polynomial.add_comp, ha, hb]
          | monomial m a =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.mul_comp,
              Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
            have hC : ν.symm (Polynomial.C a) = Polynomial.C a := ν.symm.commutes a
            rw [hC]
        exact (hmap (ν Polynomial.X)).symm.trans (ν.symm_apply_apply _)
      have hev := Polynomial.natDegree_comp (p := ν Polynomial.X) (q := ν.symm Polynomial.X)
      rw [hcomp_eq, Polynomial.natDegree_X] at hev
      exact hne hev.symm
    exact Nat.eq_one_of_mul_eq_one_right hmul
  let b : ZMod 2 := (ν Polynomial.X).coeff 0
  have hνX : ν Polynomial.X = Polynomial.X + Polynomial.C b := by
    have hlead : (ν Polynomial.X).leadingCoeff = 1 := by
      have hnz : (ν Polynomial.X).leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.natDegree_pos_iff_degree_pos.mp
          (by omega) |> Polynomial.ne_zero_of_degree_gt)
      match h : (ν Polynomial.X).leadingCoeff with
      | ⟨0, _⟩ => exact absurd h hnz
      | ⟨1, _⟩ => rfl
    ext i
    rcases Nat.lt_trichotomy i 1 with hi0 | rfl | hi1
    · obtain rfl := Nat.lt_one_iff.mp hi0
      simp [b]
    · have hlc : (ν Polynomial.X).coeff 1 = (ν Polynomial.X).leadingCoeff := by
        rw [← hdeg_inv]; rfl
      rw [hlc, hlead]
      simp [Polynomial.coeff_X]
    · have h0 : (ν Polynomial.X).coeff i = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hi0 : i ≠ 0 := by omega
      have hi1' : 1 ≠ i := by omega
      simp [h0, Polynomial.coeff_X, Polynomial.coeff_C, hi0, hi1']
  let q : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X
  have htwo : (1 + 1 : Polynomial (ZMod 2)) = 0 := by
    have h2z : (1 + 1 : ZMod 2) = 0 := by decide
    rw [← map_one Polynomial.C, ← map_add, h2z, map_zero]
  have hδq : δ q = 0 := by
    have hX2 : δ (Polynomial.X * Polynomial.X) = Polynomial.C b * δ Polynomial.X := by
      rw [hδ_leib Polynomial.X Polynomial.X, hνX, add_mul]
      have h2 : δ Polynomial.X * Polynomial.X + Polynomial.X * δ Polynomial.X = 0 := by
        calc δ Polynomial.X * Polynomial.X + Polynomial.X * δ Polynomial.X
            = (1 + 1 : Polynomial (ZMod 2)) * (Polynomial.X * δ Polynomial.X) := by ring
          _ = 0 := by rw [htwo, zero_mul]
      calc δ Polynomial.X * Polynomial.X +
            (Polynomial.X * δ Polynomial.X + Polynomial.C b * δ Polynomial.X)
          = (δ Polynomial.X * Polynomial.X + Polynomial.X * δ Polynomial.X) +
              Polynomial.C b * δ Polynomial.X := by ring
        _ = Polynomial.C b * δ Polynomial.X := by rw [h2, zero_add]
    have hCbX : δ (Polynomial.C b * Polynomial.X) = Polynomial.C b * δ Polynomial.X := by
      rw [hδ_leib (Polynomial.C b) Polynomial.X, hδ_C, zero_mul, zero_add]
      have hC_alg : Polynomial.C b = algebraMap (ZMod 2) (Polynomial (ZMod 2)) b := rfl
      rw [hC_alg, ν.commutes]
    have h2 : Polynomial.C b * δ Polynomial.X + Polynomial.C b * δ Polynomial.X = 0 := by
      calc Polynomial.C b * δ Polynomial.X + Polynomial.C b * δ Polynomial.X
          = (1 + 1 : Polynomial (ZMod 2)) * (Polynomial.C b * δ Polynomial.X) := by ring
        _ = 0 := by rw [htwo, zero_mul]
    calc δ q = δ (Polynomial.X * Polynomial.X) + δ (Polynomial.C b * Polynomial.X) := by
          simp only [q, sq, hδ_add]
      _ = Polynomial.C b * δ Polynomial.X + Polynomial.C b * δ Polynomial.X := by rw [hX2, hCbX]
      _ = 0 := h2
  have hdq : d (ι q) = 0 := by
    have h1 := mul_ι_piVolume hω ⟨d (ι q), d_ι_mem_degOne hc q⟩
    change ω * ι (δ q) = d (ι q) at h1
    rw [hδq, map_zero, mul_zero] at h1
    exact h1.symm
  obtain ⟨c, hc_eq⟩ := ((isConnected_def ι d).mp hconn q).mp hdq
  have hcoeff2 := congrArg (fun f : Polynomial (ZMod 2) ↦ f.coeff 2) hc_eq
  have h1 : Polynomial.C c = algebraMap (ZMod 2) (Polynomial (ZMod 2)) c := rfl
  rw [← h1] at hcoeff2
  simp [q] at hcoeff2

end PolynomialExamples

end DifferentialCalculus
