module

public import PaperLib.InformationTheory.Entropy.PolymatroidCone.AlmostEntropic

import PaperLib.InformationTheory.Entropy.SlepianWolf
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# The Ahlswede–Körner Downward Shift and the Ahlswede–Körner Lemma

The coordinate downward shift `ahlswedeKornerShift` and the Ahlswede–Körner downward reduction
`ahlswedeKornerDown` ($f \downarrow^w$), preservation of polymatroid rank functions and symmetries,
resolved base cases and sharpness beyond $\alpha = f(I) - f(I \setminus \{w\})$, and the
Ahlswede–Körner Lemma (`isAlmostEntropic_ahlswedeKornerDown`).

## Main definitions

- `PaperLib.InformationTheory.ahlswedeKornerShift`: coordinate downward shift at $w$ by $\beta$.
- `PaperLib.InformationTheory.ahlswedeKornerDown`: Ahlswede–Körner downward reduction
  $f \downarrow^w$.

## Main results

- `PaperLib.InformationTheory.condRank_ahlswedeKornerDown_univ_erase`,
  `PaperLib.InformationTheory.IsPolymatroidRank.ahlswedeKornerDown`,
  `PaperLib.InformationTheory.IsSetSymmetric.ahlswedeKornerDown`,
  `PaperLib.InformationTheory.ahlswedeKornerDown_eq_self_of_univ_eq_erase`,
  `PaperLib.InformationTheory.isAlmostEntropic_ahlswedeKornerDown_of_condRank_eq_zero`,
  `PaperLib.InformationTheory.ahlswedeKornerDown_eq_zero_of_subsingleton`,
  `PaperLib.InformationTheory.isEntropicRank_ahlswedeKornerDown_of_subsingleton`,
  `PaperLib.InformationTheory.isAlmostEntropic_ahlswedeKornerDown_of_subsingleton`,
  `PaperLib.InformationTheory.not_isPolymatroidRank_ahlswedeKornerShift_of_gt`,
  `PaperLib.InformationTheory.not_isAlmostEntropic_ahlswedeKornerShift_of_gt`.
- `PaperLib.InformationTheory.continuous_ahlswedeKornerDown`,
  `PaperLib.InformationTheory.IsEntropicRank.isAlmostEntropic_ahlswedeKornerDown`,
  `PaperLib.InformationTheory.isAlmostEntropic_ahlswedeKornerDown`.

## References

- K. Makarychev, Y. Makarychev, A. Romashchenko, and N. Vereshchagin, *A new class of
  non-Shannon-type inequalities for entropies*, Comm. Inform. Systems 2 (2002), 147–166,
  DOI: `10.4310/cis.2002.v2.n2.a3`.
- R. W. Yeung, *A framework for linear information inequalities*,
  IEEE Trans. Inform. Theory 43 (1997), 1924–1934, DOI: `10.1109/18.641556`.
- Z. Zhang and R. W. Yeung, *On characterization of entropy function via information inequalities*,
  IEEE Trans. Inform. Theory 44 (1998), 1440–1452, DOI: `10.1109/18.681320`.
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge University Press, 2011.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open _root_.InformationTheory

namespace PaperLib.InformationTheory

/-! ### The coordinate downward shift and the Ahlswede–Körner downward reduction -/

section Definitions

variable {I : Type*} [DecidableEq I]

/-- Coordinate downward shift of a set function `f : Finset I → ℝ` at `w : I` by `β : ℝ`:
subsets containing `w` are shifted by `-β`, while subsets not containing `w` are unchanged. -/
def ahlswedeKornerShift (f : Finset I → ℝ) (w : I) (β : ℝ) : Finset I → ℝ :=
  fun A ↦ if w ∈ A then f A - β else f A

/-- Definitional unfolding of `ahlswedeKornerShift`. -/
lemma ahlswedeKornerShift_def (f : Finset I → ℝ) (w : I) (β : ℝ) :
    ahlswedeKornerShift f w β = fun A ↦ if w ∈ A then f A - β else f A := by rfl

/-- Evaluation of `ahlswedeKornerShift f w β` on `A : Finset I`. -/
@[simp, grind =] lemma ahlswedeKornerShift_apply (f : Finset I → ℝ) (w : I) (β : ℝ)
    (A : Finset I) :
    ahlswedeKornerShift f w β A = if w ∈ A then f A - β else f A := by rfl

/-- When `w ∉ A`, `ahlswedeKornerShift f w β A = f A`. -/
lemma ahlswedeKornerShift_of_notMem (f : Finset I → ℝ) {w : I} (β : ℝ) {A : Finset I}
    (hw : w ∉ A) : ahlswedeKornerShift f w β A = f A := by
  rw [ahlswedeKornerShift_apply, ite_eq_right hw]

/-- When `w ∈ A`, `ahlswedeKornerShift f w β A = f A - β`. -/
lemma ahlswedeKornerShift_of_mem (f : Finset I → ℝ) {w : I} (β : ℝ) {A : Finset I}
    (hw : w ∈ A) : ahlswedeKornerShift f w β A = f A - β := by
  rw [ahlswedeKornerShift_apply, ite_eq_left hw]

/-- `ahlswedeKornerShift` leaves the value at `∅` unchanged. -/
@[grind =] lemma ahlswedeKornerShift_empty (f : Finset I → ℝ) (w : I) (β : ℝ) :
    ahlswedeKornerShift f w β ∅ = f ∅ := by
  simp [ahlswedeKornerShift_apply]

/-- Shifting by `0` recovers `f`. -/
@[simp, grind =] lemma ahlswedeKornerShift_zero (f : Finset I → ℝ) (w : I) :
    ahlswedeKornerShift f w 0 = f := by
  ext A; simp [ahlswedeKornerShift_apply]

/-- The **Ahlswede–Körner downward reduction** $f \downarrow^w$ of a set function `f : Finset I → ℝ`
at `w : I`, defined by shifting subsets containing `w` downward by
$\alpha = f(I) - f(I \setminus \{w\})$. -/
def ahlswedeKornerDown [Fintype I] (f : Finset I → ℝ) (w : I) : Finset I → ℝ :=
  ahlswedeKornerShift f w (f Finset.univ - f (Finset.univ.erase w))

/-- Definitional unfolding of `ahlswedeKornerDown`. -/
lemma ahlswedeKornerDown_def [Fintype I] (f : Finset I → ℝ) (w : I) :
    ahlswedeKornerDown f w =
      ahlswedeKornerShift f w (f Finset.univ - f (Finset.univ.erase w)) := by rfl

/-- Evaluation of `ahlswedeKornerDown f w` on `A : Finset I`. -/
@[simp, grind =] lemma ahlswedeKornerDown_apply [Fintype I] (f : Finset I → ℝ) (w : I)
    (A : Finset I) :
    ahlswedeKornerDown f w A =
      if w ∈ A then f A - (f Finset.univ - f (Finset.univ.erase w)) else f A := by rfl

/-- When `w ∉ A`, `ahlswedeKornerDown f w A = f A`. -/
lemma ahlswedeKornerDown_of_notMem [Fintype I] (f : Finset I → ℝ) {w : I} {A : Finset I}
    (hw : w ∉ A) : ahlswedeKornerDown f w A = f A := by
  rw [ahlswedeKornerDown_apply, ite_eq_right hw]

/-- When `w ∈ A`, `ahlswedeKornerDown f w A = f A - (f Finset.univ - f (Finset.univ.erase w))`. -/
lemma ahlswedeKornerDown_of_mem [Fintype I] (f : Finset I → ℝ) {w : I} {A : Finset I}
    (hw : w ∈ A) :
    ahlswedeKornerDown f w A = f A - (f Finset.univ - f (Finset.univ.erase w)) := by
  rw [ahlswedeKornerDown_apply, ite_eq_left hw]

/-- `ahlswedeKornerDown f w ∅ = f ∅`. -/
@[grind =] lemma ahlswedeKornerDown_empty [Fintype I] (f : Finset I → ℝ) (w : I) :
    ahlswedeKornerDown f w ∅ = f ∅ := by
  simp [ahlswedeKornerDown_apply]

/-- After the Ahlswede–Körner downward reduction at `w`, the conditional rank of `{w}` given
`Finset.univ.erase w` vanishes. -/
@[simp, grind =] theorem condRank_ahlswedeKornerDown_univ_erase [Fintype I]
    (f : Finset I → ℝ) (w : I) :
    condRank (ahlswedeKornerDown f w) {w} (Finset.univ.erase w) = 0 := by
  have hunion : ({w} : Finset I) ∪ Finset.univ.erase w = Finset.univ := by
    rw [Finset.singleton_union, Finset.insert_erase (Finset.mem_univ w)]
  rw [condRank_def, hunion, ahlswedeKornerDown_of_mem f (Finset.mem_univ w),
    ahlswedeKornerDown_of_notMem f (Finset.notMem_erase w Finset.univ)]
  ring

end Definitions

/-! ### Polymatroid preservation, symmetry preservation, base cases, and sharpness -/

section PolymatroidAndSharpness

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The Ahlswede–Körner downward reduction preserves polymatroid rank functions. -/
theorem IsPolymatroidRank.ahlswedeKornerDown {f : Finset I → ℝ} (hf : IsPolymatroidRank f)
    (w : I) : IsPolymatroidRank (PaperLib.InformationTheory.ahlswedeKornerDown f w) := by
  refine ⟨by simp [hf.map_empty], fun S T hST ↦ ?_, fun S T ↦ ?_⟩
  · simp only [ahlswedeKornerDown_apply]
    by_cases hwS : w ∈ S <;> by_cases hwT : w ∈ T
    · simp only [hwS, hwT, ↓reduceIte]; linarith [hf.mono hST]
    · exact False.elim (hwT (hST hwS))
    · simp only [hwS, hwT, ↓reduceIte]
      have hsub : T.erase w ⊆ Finset.univ.erase w :=
        Finset.erase_subset_erase w (Finset.subset_univ T)
      have hdim := hf.insert_sub_le_insert_sub hsub w
      rw [Finset.insert_erase (Finset.mem_univ w), Finset.insert_erase hwT] at hdim
      have hST' : S ⊆ T.erase w := Finset.subset_erase.mpr ⟨hST, hwS⟩
      linarith [hf.mono hST']
    · simp only [hwS, hwT, ↓reduceIte]; exact hf.mono hST
  · simp only [ahlswedeKornerDown_apply, Finset.mem_union, Finset.mem_inter]
    by_cases hwS : w ∈ S <;> by_cases hwT : w ∈ T <;>
      { simp only [hwS, hwT, or_true, or_false, and_true, and_false, ↓reduceIte]
        linarith [hf.submodular S T] }

/-- The Ahlswede–Körner downward reduction at `w` preserves symmetry between any two elements
`a, b ≠ w`. -/
theorem IsSetSymmetric.ahlswedeKornerDown {f : Finset I → ℝ} {a b w : I}
    (haw : a ≠ w) (hbw : b ≠ w) (hsym : IsSetSymmetric f a b) :
    IsSetSymmetric (PaperLib.InformationTheory.ahlswedeKornerDown f w) a b := by
  rw [isSetSymmetric_iff] at hsym ⊢
  intro A
  simp only [ahlswedeKornerDown_apply, hsym A]
  have hw_iff : w ∈ A.image (Equiv.swap a b) ↔ w ∈ A := by
    simp only [Finset.mem_image]
    refine ⟨?_, fun hw ↦ ⟨w, hw, Equiv.swap_apply_of_ne_of_ne haw.symm hbw.symm⟩⟩
    rintro ⟨y, hy, hyw⟩
    have h1 := congrArg (Equiv.swap a b) hyw
    rw [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne haw.symm hbw.symm] at h1
    exact h1 ▸ hy
  by_cases hw : w ∈ A <;> simp [hw, hw_iff.mpr, mt hw_iff.mp]

/-- **Base case 1 (zero marginal conditional rank)**:
if `f Finset.univ = f (Finset.univ.erase w)`, then `ahlswedeKornerDown f w = f`. -/
theorem ahlswedeKornerDown_eq_self_of_univ_eq_erase {f : Finset I → ℝ} {w : I}
    (hw : f Finset.univ = f (Finset.univ.erase w)) :
    ahlswedeKornerDown f w = f := by
  rw [ahlswedeKornerDown_def, hw, sub_self, ahlswedeKornerShift_zero]

/-- If `f` is almost entropic and `condRank f {w} (Finset.univ.erase w) = 0`, then
`ahlswedeKornerDown f w` is almost entropic. -/
theorem isAlmostEntropic_ahlswedeKornerDown_of_condRank_eq_zero {f : Finset I → ℝ} {w : I}
    (hf : IsAlmostEntropic f) (hw : condRank f {w} (Finset.univ.erase w) = 0) :
    IsAlmostEntropic (ahlswedeKornerDown f w) := by
  have hunion : ({w} : Finset I) ∪ Finset.univ.erase w = Finset.univ := by
    rw [Finset.singleton_union, Finset.insert_erase (Finset.mem_univ w)]
  rw [condRank_def, hunion, sub_eq_zero] at hw
  rwa [ahlswedeKornerDown_eq_self_of_univ_eq_erase hw]

/-- **Base case 2 (`Subsingleton I`)**: on a subsingleton index type `I` (i.e. $|I| \le 1$), any set
function `f` with `f ∅ = 0` satisfies `ahlswedeKornerDown f w = 0`. -/
theorem ahlswedeKornerDown_eq_zero_of_subsingleton [Subsingleton I] {f : Finset I → ℝ}
    (hf : f ∅ = 0) (w : I) : ahlswedeKornerDown f w = 0 := by
  ext A
  have herase : (Finset.univ : Finset I).erase w = ∅ := by
    ext x; simp [Subsingleton.elim x w]
  by_cases hw : w ∈ A
  · have hA : A = Finset.univ := by
      ext x; simp [Subsingleton.elim x w, hw]
    rw [ahlswedeKornerDown_of_mem f hw, hA, herase, hf, sub_zero, sub_self, Pi.zero_apply]
  · have hA : A = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      rwa [Subsingleton.elim x w]
    rw [ahlswedeKornerDown_of_notMem f hw, hA, hf, Pi.zero_apply]

/-- On a subsingleton index type `I`, `ahlswedeKornerDown f w` is an entropic rank function for any
set function `f` with `f ∅ = 0`. -/
theorem isEntropicRank_ahlswedeKornerDown_of_subsingleton [Subsingleton I] {f : Finset I → ℝ}
    (hf : f ∅ = 0) (w : I) : IsEntropicRank (ahlswedeKornerDown f w) := by
  rw [ahlswedeKornerDown_eq_zero_of_subsingleton hf w]
  exact IsEntropicRank.zero

/-- On a subsingleton index type `I`, `ahlswedeKornerDown f w` is almost entropic for any set
function `f` with `f ∅ = 0`. -/
theorem isAlmostEntropic_ahlswedeKornerDown_of_subsingleton [Subsingleton I] {f : Finset I → ℝ}
    (hf : f ∅ = 0) (w : I) : IsAlmostEntropic (ahlswedeKornerDown f w) :=
  (isEntropicRank_ahlswedeKornerDown_of_subsingleton hf w).isAlmostEntropic

/-- **Sharpness of the Ahlswede–Körner shift threshold**:
if `β > f Finset.univ - f (Finset.univ.erase w)`, then `ahlswedeKornerShift f w β` violates
monotonicity between `Finset.univ.erase w` and `Finset.univ` and is therefore not a polymatroid
rank function. -/
theorem not_isPolymatroidRank_ahlswedeKornerShift_of_gt (f : Finset I → ℝ) (w : I) {β : ℝ}
    (hβ : f Finset.univ - f (Finset.univ.erase w) < β) :
    ¬ IsPolymatroidRank (ahlswedeKornerShift f w β) := by
  intro hpoly
  have hmono := hpoly.mono (Finset.erase_subset w Finset.univ)
  rw [ahlswedeKornerShift_of_notMem f β (Finset.notMem_erase w Finset.univ),
    ahlswedeKornerShift_of_mem f β (Finset.mem_univ w)] at hmono
  linarith

/-- **Sharpness of the Ahlswede–Körner shift threshold for almost entropic profiles**: if
`β > f Finset.univ - f (Finset.univ.erase w)`, then `ahlswedeKornerShift f w β` is not almost
entropic. -/
theorem not_isAlmostEntropic_ahlswedeKornerShift_of_gt (f : Finset I → ℝ) (w : I) {β : ℝ}
    (hβ : f Finset.univ - f (Finset.univ.erase w) < β) :
    ¬ IsAlmostEntropic (ahlswedeKornerShift f w β) :=
  fun haent ↦ not_isPolymatroidRank_ahlswedeKornerShift_of_gt f w hβ haent.isPolymatroidRank

end PolymatroidAndSharpness

/-! ### Continuity and the Ahlswede–Körner Lemma -/

section AhlswedeKornerLemma

/-- For fixed `w : I`, the Ahlswede–Körner downward reduction `fun f ↦ ahlswedeKornerDown f w`
is continuous in the product topology on `Finset I → ℝ`. -/
theorem continuous_ahlswedeKornerDown {I : Type*} [Fintype I] [DecidableEq I] (w : I) :
    Continuous (fun f : Finset I → ℝ ↦ ahlswedeKornerDown f w) := by
  refine continuous_pi fun A ↦ ?_
  by_cases hw : w ∈ A
  · simp only [ahlswedeKornerDown_of_mem _ hw]
    exact (continuous_apply A).sub
      ((continuous_apply Finset.univ).sub (continuous_apply (Finset.univ.erase w)))
  · simp only [ahlswedeKornerDown_of_notMem _ hw]
    exact continuous_apply A

private lemma pmf_map_apply_fintype' {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (f : α → β) (y : β) :
    p.map f y = ∑ x : α, if f x = y then p x else 0 := by
  rw [PMF.map_apply, tsum_fintype]
  exact Finset.sum_congr rfl fun x _ ↦ by
    by_cases h : f x = y <;> [simp [h]; simp [h, Ne.symm h]]

private lemma pmf_pi_map {Ω β : Type*} [Finite Ω] (n : ℕ) (p : PMF Ω) (f : Ω → β) :
    (PMF.pi fun _ : Fin n ↦ p).map (fun y t ↦ f (y t)) = PMF.pi (fun _ : Fin n ↦ p.map f) := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  classical
  ext b
  rw [pmf_map_apply_fintype', PMF.pi_apply]
  simp_rw [pmf_map_apply_fintype']
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : (fun t ↦ f (y t)) = b
  · rw [ite_eq_left hy, PMF.pi_apply]
    exact Finset.prod_congr rfl fun t _ ↦ (ite_eq_left (congrFun hy t)).symm
  · rw [ite_eq_right hy]
    obtain ⟨t₀, ht₀⟩ : ∃ t, f (y t) ≠ b t := not_forall.mp (hy ∘ funext)
    exact (Finset.prod_eq_zero (Finset.mem_univ t₀) (ite_eq_right ht₀)).symm

private abbrev akExtAlphabet {I : Type*} (X : I → Type) (n M : ℕ) : Option I → Type
  | none => Fin M
  | some i => Fin n → X i

private instance instFintypeAkExtAlphabet {I : Type*} {X : I → Type} [∀ i, Fintype (X i)]
    {n M : ℕ} : ∀ o : Option I, Fintype (akExtAlphabet X n M o)
  | none => inferInstance
  | some _ => inferInstance

private lemma exists_isAlmostEntropic_bin_profile
    {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]
    (p : PMF (∀ i : I, X i)) {f : Finset I → ℝ}
    (hp : ∀ S : Finset I, f S = pmfShannonEntropyReal (p.map S.restrict))
    (w : I) {n M : ℕ} (hn : 1 ≤ n) (φ : (Fin n → X w) → Fin M)
    {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hlog_M : Real.log (M : ℝ) ≤ Real.log 2 + (n : ℝ) *
      (f Finset.univ - f (Finset.univ.erase w) + 2 * δ))
    (hfano_bound :
      (n : ℝ) * f Finset.univ -
          pmfShannonEntropyReal
            ((PMF.pi fun _ : Fin n ↦ p.map (fun x ↦ (x w, (Finset.univ.erase w).restrict x))).map
              fun y ↦ (fun t ↦ (y t).2, φ (fun t ↦ (y t).1))) ≤
        Real.log 2 + R) :
    ∃ g : Finset I → ℝ, IsAlmostEntropic g ∧
      ∀ S : Finset I,
        |(n : ℝ) * (g S - ahlswedeKornerDown f w S)| ≤
          2 * (n : ℝ) * δ + (2 * Real.log 2 + R) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let U_set : Finset I := Finset.univ.erase w
  let e_w : (∀ i : I, X i) → X w × (∀ i : ↥U_set, X i.1) := fun x ↦ (x w, U_set.restrict x)
  let q : PMF (X w × (∀ i : ↥U_set, X i.1)) := p.map e_w
  let p_n : PMF (Fin n → ∀ i : I, X i) := PMF.pi fun _ : Fin n ↦ p
  let Φ : (Fin n → ∀ i : I, X i) → (∀ o : Option I, akExtAlphabet X n M o) := fun y o ↦
    match o with
    | none => φ (fun t ↦ y t w)
    | some i => fun t ↦ y t i
  let P_ext : PMF (∀ o : Option I, akExtAlphabet X n M o) := p_n.map Φ
  let H : Finset (Option I) → ℝ := fun A ↦ pmfShannonEntropyReal (P_ext.map A.restrict)
  have hH_ent : IsEntropicRank H :=
    isEntropicRank_iff_exists_pi_fintype.mpr
      ⟨akExtAlphabet X n M, inferInstance, P_ext, fun _ ↦ rfl⟩
  have hH_poly : IsPolymatroidRank H := hH_ent.isPolymatroidRank
  have hH_some : ∀ S : Finset I, H (S.image Option.some) = (n : ℝ) * f S := fun S ↦ by
    let ρ_S : (∀ o : ↥(S.image Option.some), akExtAlphabet X n M o.1) →
        (Fin n → ∀ i : ↥S, X i.1) :=
      fun z t i ↦ z ⟨some i.1, Finset.mem_image_of_mem Option.some i.2⟩ t
    have hρ_inj : Function.Injective ρ_S := fun z₁ z₂ h ↦ by
      ext ⟨o, ho⟩
      obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp ho
      ext t
      exact congrFun (congrFun h t) ⟨i, hiS⟩
    have hmap_eq : (P_ext.map (S.image Option.some).restrict).map ρ_S =
        PMF.pi (fun _ : Fin n ↦ p.map S.restrict) := by
      dsimp only [P_ext, p_n]
      rw [PMF.map_comp, PMF.map_comp, ← pmf_pi_map n p S.restrict]
      rfl
    dsimp only [H]
    rw [← pmfShannonEntropyReal_map_of_injective _ hρ_inj, hmap_eq,
      pmfShannonEntropyReal_pi_const, hp S]
  have hH_insert_w : ∀ S : Finset I, w ∈ S →
      H (insert none (S.image Option.some)) = (n : ℝ) * f S := fun S hw ↦ by
    let ι_Sw : (Fin n → ∀ i : ↥S, X i.1) →
        (∀ o : ↥(insert none (S.image Option.some)), akExtAlphabet X n M o.1) := fun z o ↦
      match hm : o.1 with
      | none => φ (fun t ↦ z t ⟨w, hw⟩)
      | some i =>
        have hiS : i ∈ S := by
          have h2 := o.2; rw [hm] at h2; simpa using h2
        fun t ↦ z t ⟨i, hiS⟩
    have hι_inj : Function.Injective ι_Sw := fun z₁ z₂ h ↦ by
      ext t ⟨i, hiS⟩
      have ho : some i ∈ insert none (S.image Option.some) :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem Option.some hiS)
      exact congrFun (congrFun h ⟨some i, ho⟩) t
    have hmap_eq : P_ext.map (insert none (S.image Option.some)).restrict =
        (PMF.pi fun _ : Fin n ↦ p.map S.restrict).map ι_Sw := by
      dsimp only [P_ext, p_n]
      rw [PMF.map_comp, ← pmf_pi_map n p S.restrict, PMF.map_comp]
      refine congrArg p_n.map (funext fun y ↦ ?_)
      ext ⟨o, ho⟩
      cases o <;> rfl
    dsimp only [H]
    rw [hmap_eq, pmfShannonEntropyReal_map_of_injective _ hι_inj,
      pmfShannonEntropyReal_pi_const, hp S]
  have hH_none_eq : H {none} = pmfShannonEntropyReal (P_ext.map fun z ↦ z none) := by
    let ρ_none : (∀ o : ↥({none} : Finset (Option I)), akExtAlphabet X n M o.1) → Fin M :=
      fun z ↦ z ⟨none, Finset.mem_singleton_self none⟩
    have hρ_inj : Function.Injective ρ_none := fun z₁ z₂ h ↦ by
      ext ⟨o, ho⟩
      obtain rfl := Finset.mem_singleton.mp ho
      exact h
    have hmap_eq :
        (P_ext.map ({none} : Finset (Option I)).restrict).map ρ_none =
          P_ext.map (fun z ↦ z none) := by
      rw [PMF.map_comp]; rfl
    dsimp only [H]
    rw [← pmfShannonEntropyReal_map_of_injective _ hρ_inj, hmap_eq]
  have hH_none_le : H {none} ≤ Real.log 2 + (n : ℝ) * (f Finset.univ - f U_set + 2 * δ) := by
    rw [hH_none_eq]
    have hcard : pmfShannonEntropyReal (P_ext.map fun z ↦ z none) ≤ Real.log (M : ℝ) := by
      simpa using pmfShannonEntropyReal_le_log_card (P_ext.map fun z ↦ z none)
    exact hcard.trans hlog_M
  have hH_UZ : H (insert none (U_set.image Option.some)) =
      pmfShannonEntropyReal
        ((PMF.pi fun _ : Fin n ↦ q).map fun y ↦
          (fun t ↦ (y t).2, φ (fun t ↦ (y t).1))) := by
    let ρ_UZ :
        (∀ o : ↥(insert none (U_set.image Option.some)), akExtAlphabet X n M o.1) →
          (Fin n → ∀ i : ↥U_set, X i.1) × Fin M :=
      fun z ↦
        (fun t i ↦
          z ⟨some i.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem Option.some i.2)⟩ t,
          z ⟨none, Finset.mem_insert_self none _⟩)
    have hρ_inj : Function.Injective ρ_UZ := fun z₁ z₂ h ↦ by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      ext ⟨o, ho⟩
      rcases Finset.mem_insert.mp ho with rfl | hsome
      · exact h2
      · obtain ⟨i, hiU, rfl⟩ := Finset.mem_image.mp hsome
        ext t
        exact congrFun (congrFun h1 t) ⟨i, hiU⟩
    have hmap_eq :
        (P_ext.map (insert none (U_set.image Option.some)).restrict).map ρ_UZ =
          (PMF.pi fun _ : Fin n ↦ q).map (fun y ↦ (fun t ↦ (y t).2, φ (fun t ↦ (y t).1))) := by
      dsimp only [P_ext, q, p_n]
      rw [PMF.map_comp, PMF.map_comp, ← pmf_pi_map n p e_w, PMF.map_comp]
      rfl
    dsimp only [H]
    rw [← pmfShannonEntropyReal_map_of_injective _ hρ_inj, hmap_eq]
  have hfano_H : (n : ℝ) * f Finset.univ - H (insert none (U_set.image Option.some)) ≤
      Real.log 2 + R := by
    rwa [hH_UZ]
  let G : Finset I → ℝ := fun S ↦ (H (insert none (S.image Option.some)) - H {none}) / (n : ℝ)
  have hG_aent : IsAlmostEntropic G := by
    let zNone : (∀ o : Option I, akExtAlphabet X n M o) → Fin M := fun z ↦ z none
    let zSome : (∀ o : Option I, akExtAlphabet X n M o) → (∀ i : I, Fin n → X i) :=
      fun z i ↦ z (some i)
    let F_b : Fin M → Finset I → ℝ := fun b S ↦
      if hb : P_ext.map zNone b ≠ 0 then
        ((P_ext.map zNone b).toReal / (n : ℝ)) *
          pmfShannonEntropyReal (((P_ext.fiberCond zNone b hb).map zSome).map S.restrict)
      else 0
    have hFb_aent : ∀ b ∈ (Finset.univ : Finset (Fin M)), IsAlmostEntropic (F_b b) :=
      fun b _ ↦ by
        by_cases hb : P_ext.map zNone b = 0
        · have hzero : F_b b = 0 := by ext S; dsimp only [F_b]; simp [hb]
          rw [hzero]; exact IsAlmostEntropic.zero
        · let f_b : Finset I → ℝ := fun S ↦
            pmfShannonEntropyReal (((P_ext.fiberCond zNone b hb).map zSome).map S.restrict)
          have hfb_ent : IsEntropicRank f_b :=
            isEntropicRank_iff_exists_pi_fintype.mpr
              ⟨fun i ↦ Fin n → X i, inferInstance,
                (P_ext.fiberCond zNone b hb).map zSome, fun _ ↦ rfl⟩
          have hc_nn : 0 ≤ (P_ext.map zNone b).toReal / (n : ℝ) :=
            div_nonneg ENNReal.toReal_nonneg hn_pos.le
          have hsmul : F_b b = ((P_ext.map zNone b).toReal / (n : ℝ)) • f_b := by
            ext S; dsimp only [F_b, f_b]; rw [dite_eq_left hb, Pi.smul_apply, smul_eq_mul]
          rw [hsmul]
          exact hfb_ent.isAlmostEntropic.smul hc_nn
    have hG_eq : G = fun S ↦ ∑ b ∈ (Finset.univ : Finset (Fin M)), F_b b S := by
      ext S
      let ρ_Sn : (∀ o : ↥(insert none (S.image Option.some)), akExtAlphabet X n M o.1) →
          (∀ i : ↥S, Fin n → X i.1) × Fin M :=
        fun z ↦
          (fun i ↦ z ⟨some i.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i.2)⟩,
            z ⟨none, Finset.mem_insert_self none _⟩)
      have hρ_inj : Function.Injective ρ_Sn := fun z₁ z₂ h ↦ by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        ext ⟨o, ho⟩
        rcases Finset.mem_insert.mp ho with rfl | hsome
        · exact h2
        · obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hsome
          exact congrFun h1 ⟨i, hiS⟩
      have hmap_eq : (P_ext.map (insert none (S.image Option.some)).restrict).map ρ_Sn =
          P_ext.map (fun z ↦ (S.restrict (zSome z), zNone z)) := by
        rw [PMF.map_comp]; rfl
      have hH_ins_eq : H (insert none (S.image Option.some)) =
          pmfShannonEntropyReal (P_ext.map (fun z ↦ (S.restrict (zSome z), zNone z))) := by
        dsimp only [H]
        rw [← pmfShannonEntropyReal_map_of_injective _ hρ_inj, hmap_eq]
      have hpair := pmfShannonEntropyReal_pair_sub_snd P_ext
        (fun z ↦ S.restrict (zSome z)) zNone
      dsimp only [G]
      rw [hH_ins_eq, hH_none_eq, show (fun z : ∀ o : Option I, akExtAlphabet X n M o ↦ z none) =
        zNone from rfl, hpair, Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp only [F_b]
      by_cases hb : P_ext.map zNone b = 0
      · simp [hb]
      · have hcomp_map : ((P_ext.fiberCond zNone b hb).map zSome).map S.restrict =
            (P_ext.fiberCond zNone b hb).map (fun z ↦ S.restrict (zSome z)) := by
          rw [PMF.map_comp]; rfl
        rw [dite_eq_left hb, dite_eq_left hb, hcomp_map, mul_div_right_comm]
    rw [hG_eq]
    exact IsAlmostEntropic.sum Finset.univ F_b hFb_aent
  have hH_none_ge :
      (n : ℝ) * (f Finset.univ - f U_set) - Real.log 2 - R ≤ H {none} := by
    have hsub := hH_poly.submodular {none} (U_set.image Option.some)
    have hunion : ({none} : Finset (Option I)) ∪ U_set.image Option.some =
        insert none (U_set.image Option.some) := Finset.singleton_union _ _
    have hinter : ({none} : Finset (Option I)) ∩ U_set.image Option.some = ∅ := by
      ext o; simp
    rw [hunion, hinter, hH_poly.map_empty, add_zero, hH_some U_set] at hsub
    linarith
  refine ⟨G, hG_aent, fun S ↦ ?_⟩
  have hmul_G : (n : ℝ) * G S = H (insert none (S.image Option.some)) - H {none} := by
    dsimp only [G]
    exact mul_div_cancel₀ _ hn_pos.ne'
  have hlog2_nn : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hnd_nn : 0 ≤ (n : ℝ) * δ := mul_nonneg hn_pos.le hδ
  have hH_none_le' : H {none} ≤
      Real.log 2 + (n : ℝ) * (f Finset.univ - f U_set) + 2 * ((n : ℝ) * δ) := by
    linarith [hH_none_le, show (n : ℝ) * (f Finset.univ - f U_set + 2 * δ) =
      (n : ℝ) * (f Finset.univ - f U_set) + 2 * ((n : ℝ) * δ) by ring]
  by_cases hw : w ∈ S
  · rw [ahlswedeKornerDown_of_mem f hw, mul_sub, hmul_G, hH_insert_w S hw]
    have hring : (n : ℝ) * f S - H {none} -
        (n : ℝ) * (f S - (f Finset.univ - f (Finset.univ.erase w))) =
        (n : ℝ) * (f Finset.univ - f U_set) - H {none} := by
      dsimp only [U_set]; ring
    rw [hring, abs_le]
    constructor <;> linarith
  · rw [ahlswedeKornerDown_of_notMem f hw, mul_sub, hmul_G]
    have hSU : S ⊆ U_set := Finset.subset_erase.mpr ⟨Finset.subset_univ S, hw⟩
    have hsub1 := hH_poly.submodular {none} (S.image Option.some)
    have hunion1 : ({none} : Finset (Option I)) ∪ S.image Option.some =
        insert none (S.image Option.some) := Finset.singleton_union _ _
    have hinter1 : ({none} : Finset (Option I)) ∩ S.image Option.some = ∅ := by
      ext o; simp
    rw [hunion1, hinter1, hH_poly.map_empty, add_zero, hH_some S] at hsub1
    have hsub2 := hH_poly.submodular (insert none (S.image Option.some)) (U_set.image Option.some)
    have hunion2 : insert none (S.image Option.some) ∪ U_set.image Option.some =
        insert none (U_set.image Option.some) := by
      rw [Finset.insert_union, Finset.union_eq_right.mpr (Finset.image_subset_image hSU)]
    have hinter2 : insert none (S.image Option.some) ∩ U_set.image Option.some =
        S.image Option.some := by
      ext o
      cases o with
      | none => simp
      | some i =>
        simp only [Finset.mem_inter, Finset.mem_insert, reduceCtorEq, false_or,
          Finset.mem_image, Option.some.injEq, exists_eq_right]
        exact ⟨fun h ↦ h.1, fun hiS ↦ ⟨hiS, hSU hiS⟩⟩
    rw [hunion2, hinter2, hH_some S, hH_some U_set] at hsub2
    have hU_split : (n : ℝ) * (f Finset.univ - f U_set) =
        (n : ℝ) * f Finset.univ - (n : ℝ) * f U_set := by ring
    rw [abs_le]
    constructor <;> linarith

private lemma exists_isAlmostEntropic_approx_ahlswedeKornerDown
    {I : Type*} [Fintype I] [DecidableEq I] {f : Finset I → ℝ} (hf : IsEntropicRank f)
    (w : I) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Finset I → ℝ, IsAlmostEntropic g ∧
      ∀ S : Finset I, |g S - ahlswedeKornerDown f w S| ≤ ε := by
  have hf_poly : IsPolymatroidRank f := hf.isPolymatroidRank
  rcases isEntropicRank_iff_exists_pi_fintype.mp hf with ⟨X, hFin, p, hp⟩
  let _ : ∀ i, Fintype (X i) := hFin
  classical
  obtain ⟨x₀, _⟩ := p.support_nonempty
  have : Nonempty (X w) := ⟨x₀ w⟩
  let U_set : Finset I := Finset.univ.erase w
  let e_w : (∀ i : I, X i) → X w × (∀ i : ↥U_set, X i.1) := fun x ↦ (x w, U_set.restrict x)
  have he_w_inj : Function.Injective e_w := fun x₁ x₂ h ↦ by
    obtain ⟨hw_eq, hU_eq⟩ := Prod.mk.inj h
    ext i
    by_cases hi : i = w
    · exact hi ▸ hw_eq
    · exact congrFun hU_eq ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
  have huniv_inj : Function.Injective (Finset.univ.restrict : (∀ i : I, X i) → _) :=
    fun x₁ x₂ h ↦ funext fun i ↦ congrFun h ⟨i, Finset.mem_univ i⟩
  let q : PMF (X w × (∀ i : ↥U_set, X i.1)) := p.map e_w
  have hq_ent : pmfShannonEntropyReal q = f Finset.univ := by
    rw [hp Finset.univ, pmfShannonEntropyReal_map_of_injective p he_w_inj,
      pmfShannonEntropyReal_map_of_injective p huniv_inj]
  have hq_snd : q.map Prod.snd = p.map U_set.restrict := by
    dsimp only [q, e_w]; rw [PMF.map_comp]; rfl
  have hq_snd_ent : pmfShannonEntropyReal (q.map Prod.snd) = f U_set := by
    rw [hq_snd, hp U_set]
  set α : ℝ := f Finset.univ - f U_set
  have hα_eq : pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd) = α := by
    rw [hq_ent, hq_snd_ent]
  have hα_nn : 0 ≤ α := sub_nonneg.mpr (hf_poly.mono (Finset.erase_subset w Finset.univ))
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let V_var : ℝ :=
    ∑ z : X w × (∀ i : ↥U_set, X i.1),
      (q z).toReal *
        (condSurprisal q z -
          (pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd))) ^ 2
  have hV_nn : 0 ≤ V_var :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  let L_U : ℝ := Real.log (Fintype.card (X w) : ℝ)
  have hL_nn : 0 ≤ L_U := Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  let R : ℝ := (V_var / δ ^ 2 + 1 / δ) * L_U
  have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
  let K : ℝ := 2 * Real.log 2 + R
  have hex_n : ∃ n : ℕ, 1 ≤ n ∧ K / (n : ℝ) ≤ ε / 2 := by
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (K / (ε / 2))
    refine ⟨max n₀ 1, le_max_right n₀ 1, ?_⟩
    have hn_pos : (0 : ℝ) < (max n₀ 1 : ℕ) := Nat.cast_pos.mpr (le_max_right n₀ 1)
    have hn₀_le : (n₀ : ℝ) ≤ (max n₀ 1 : ℕ) := Nat.cast_le.mpr (le_max_left n₀ 1)
    have hlt : K < (max n₀ 1 : ℕ) * (ε / 2) :=
      (div_lt_iff₀ (by linarith : 0 < ε / 2)).mp (hn₀.trans_le hn₀_le)
    exact (div_le_iff₀ hn_pos).mpr (by linarith)
  obtain ⟨n, hn, hK_le⟩ := hex_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hex_M : ∃ M : ℕ, 1 ≤ M ∧
      Real.exp ((n : ℝ) * (α + 2 * δ)) ≤ (M : ℝ) ∧
      Real.log (M : ℝ) ≤ Real.log 2 + (n : ℝ) * (α + 2 * δ) := by
    let M₀ : ℕ := ⌈Real.exp ((n : ℝ) * (α + 2 * δ))⌉₊
    have hM₀ : 1 ≤ M₀ := Nat.ceil_pos.mpr (Real.exp_pos _)
    have hM₀_ge : Real.exp ((n : ℝ) * (α + 2 * δ)) ≤ (M₀ : ℝ) := Nat.le_ceil _
    have hM₀_le : (M₀ : ℝ) ≤ 2 * Real.exp ((n : ℝ) * (α + 2 * δ)) := by
      have hexp_ge_one : 1 ≤ Real.exp ((n : ℝ) * (α + 2 * δ)) :=
        Real.one_le_exp (mul_nonneg hn_pos.le (by linarith))
      have hlt := Nat.ceil_lt_add_one (Real.exp_nonneg ((n : ℝ) * (α + 2 * δ)))
      linarith
    refine ⟨M₀, hM₀, hM₀_ge, ?_⟩
    calc
      Real.log (M₀ : ℝ) ≤ Real.log (2 * Real.exp ((n : ℝ) * (α + 2 * δ))) :=
        Real.log_le_log (Nat.cast_pos.mpr hM₀) hM₀_le
      _ = Real.log 2 + (n : ℝ) * (α + 2 * δ) := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  obtain ⟨M, hM, hM_ge, hlog_M⟩ := hex_M
  have hbin_second : Real.exp ((n : ℝ) * (α + δ)) / (M : ℝ) ≤ 1 / ((n : ℝ) * δ) := by
    have hnd_pos : 0 < (n : ℝ) * δ := mul_pos hn_pos hδ
    have hnd_le_exp : (n : ℝ) * δ ≤ Real.exp ((n : ℝ) * δ) := by
      linarith [Real.add_one_le_exp ((n : ℝ) * δ)]
    have hexp_split : Real.exp ((n : ℝ) * (α + 2 * δ)) =
        Real.exp ((n : ℝ) * (α + δ)) * Real.exp ((n : ℝ) * δ) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      Real.exp ((n : ℝ) * (α + δ)) / (M : ℝ)
        ≤ Real.exp ((n : ℝ) * (α + δ)) / Real.exp ((n : ℝ) * (α + 2 * δ)) :=
          div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.exp_pos _) hM_ge
      _ = 1 / Real.exp ((n : ℝ) * δ) := by
          rw [hexp_split]
          field_simp [(Real.exp_pos _).ne']
      _ ≤ 1 / ((n : ℝ) * δ) := one_div_le_one_div_of_le hnd_pos hnd_le_exp
  obtain ⟨φ, hφ_fano⟩ := exists_slepianWolf_binning_condEntropy_le hn hM q hδ
  have hfano_bound :
      (n : ℝ) * f Finset.univ -
          pmfShannonEntropyReal
            ((PMF.pi fun _ : Fin n ↦ q).map fun y ↦
              (fun t ↦ (y t).2, φ (fun t ↦ (y t).1))) ≤
        Real.log 2 + R := by
    rw [← hq_ent]
    have hcoef_le :
        V_var / ((n : ℝ) * δ ^ 2) +
            Real.exp ((n : ℝ) *
              (pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd) + δ)) /
              (M : ℝ) ≤
          (V_var / δ ^ 2 + 1 / δ) / (n : ℝ) := by
      rw [hα_eq]
      have h1 : V_var / ((n : ℝ) * δ ^ 2) + 1 / ((n : ℝ) * δ) =
          (V_var / δ ^ 2 + 1 / δ) / (n : ℝ) := by
        field_simp [hn_pos.ne', hδ.ne']
      linarith [hbin_second]
    have hmul := mul_le_mul_of_nonneg_right hcoef_le (mul_nonneg hn_pos.le hL_nn)
    have hcancel :
        ((V_var / δ ^ 2 + 1 / δ) / (n : ℝ)) * ((n : ℝ) * L_U) = R := by
      dsimp only [R]
      field_simp [hn_pos.ne']
    rw [hcancel] at hmul
    exact hφ_fano.trans (by dsimp only [V_var, L_U] at hmul ⊢; linarith)
  obtain ⟨g, hg_aent, hg_bound⟩ :=
    exists_isAlmostEntropic_bin_profile p hp w hn φ hδ.le hR_nn hlog_M hfano_bound
  refine ⟨g, hg_aent, fun S ↦ ?_⟩
  have hbound_mul : |(n : ℝ) * (g S - ahlswedeKornerDown f w S)| ≤ 2 * (n : ℝ) * δ + K :=
    hg_bound S
  have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_pos hn_pos
  rw [abs_mul, hn_abs] at hbound_mul
  have hdiv := (le_div_iff₀' hn_pos).mpr hbound_mul
  have hsplit : (2 * (n : ℝ) * δ + K) / (n : ℝ) = 2 * δ + K / (n : ℝ) := by
    field_simp [hn_pos.ne']
  rw [hsplit] at hdiv
  dsimp only [δ] at hdiv
  linarith

/-- For any entropic rank function `f : Finset I → ℝ` on a finite index type `I` and any `w : I`,
the downward reduction `ahlswedeKornerDown f w` is almost entropic. -/
theorem IsEntropicRank.isAlmostEntropic_ahlswedeKornerDown
    {I : Type*} [Fintype I] [DecidableEq I] {f : Finset I → ℝ} (hf : IsEntropicRank f)
    (w : I) : IsAlmostEntropic (PaperLib.InformationTheory.ahlswedeKornerDown f w) := by
  have hex : ∀ k : ℕ, ∃ g : Finset I → ℝ, IsAlmostEntropic g ∧
      ∀ S : Finset I,
        |g S - PaperLib.InformationTheory.ahlswedeKornerDown f w S| ≤ 1 / ((k : ℝ) + 1) :=
    fun k ↦ exists_isAlmostEntropic_approx_ahlswedeKornerDown hf w (by positivity)
  choose g hg_aent hg_dist using hex
  have hinv_tendsto : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
  have hg_tendsto :
      Filter.Tendsto g Filter.atTop (nhds (PaperLib.InformationTheory.ahlswedeKornerDown f w)) := by
    rw [tendsto_pi_nhds]
    intro S
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (sub_zero (PaperLib.InformationTheory.ahlswedeKornerDown f w S) ▸
        tendsto_const_nhds.sub hinv_tendsto)
      (add_zero (PaperLib.InformationTheory.ahlswedeKornerDown f w S) ▸
        tendsto_const_nhds.add hinv_tendsto)
      (fun k ↦ by linarith [(abs_sub_le_iff.mp (hg_dist k S)).2])
      (fun k ↦ by linarith [(abs_sub_le_iff.mp (hg_dist k S)).1])
  rw [isAlmostEntropic_iff]
  exact isClosed_closure.mem_of_tendsto hg_tendsto
    (Filter.Eventually.of_forall fun k ↦ isAlmostEntropic_iff.mp (hg_aent k))

/-- **The Ahlswede–Körner Lemma** (Ahlswede–Gács–Körner 1976;
Makarychev–Makarychev–Romashchenko–Vereshchagin 2002, Lemma 5; Matúš 2007, Theorem 3;
Kaced 2013, Lemma 1; Matúš–Csirmaz 2016, Lemma 3):
for any finite index type `I`, any almost entropic profile `f : Finset I → ℝ`, and any element
`w : I`, the downward reduction `ahlswedeKornerDown f w` is almost entropic. -/
theorem isAlmostEntropic_ahlswedeKornerDown {I : Type*} [Fintype I] [DecidableEq I]
    {f : Finset I → ℝ} (hf : IsAlmostEntropic f) (w : I) :
    IsAlmostEntropic (ahlswedeKornerDown f w) := by
  have hsub : (fun g : Finset I → ℝ ↦ ahlswedeKornerDown g w) '' closure (entropicRegion I) ⊆
      closure (entropicRegion I) :=
    (image_closure_subset_closure_image (continuous_ahlswedeKornerDown w)).trans
      (closure_minimal
        (by
          rintro _ ⟨g, hg, rfl⟩
          exact isAlmostEntropic_iff.mp
            ((mem_entropicRegion_iff.mp hg).isAlmostEntropic_ahlswedeKornerDown w))
        isClosed_closure)
  exact isAlmostEntropic_iff.mpr (hsub ⟨f, isAlmostEntropic_iff.mp hf, rfl⟩)

end AhlswedeKornerLemma

end PaperLib.InformationTheory

end
