module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenLusztig

/-!
# Type-1 Weight Modules over $U_q(\mathfrak{so}_{2r})$

This module defines the `ℂ`-linear monoidal category `SoEvenMod r hr t ht` of finite-dimensional
type-1 weight modules over the Lusztig quantum group $U_q(\mathfrak{so}_{2r})$ at parameter
`q = exp(π i t)` (`qDiff t ≠ 0`).

Each object carries a finite weight-space decomposition via mutually orthogonal idempotents
`wtProj`, raising/lowering operators `opE`, `opF` satisfying the quantum Chevalley commutator
relation, and vanishing of all degree-`ν` elements in the Lusztig radical `lusztigRad r t ν`.
We establish the universal word-commutator identities `[E_i, F_w]` and `[E_w, F_i]`, a general
unique-highest-weight criterion for radical vanishing (used on the minuscule representations),
finite biproducts, and the `ℂ`-linear monoidal structure via the twisted coproduct `rCoprod`.
-/

@[expose] public section

namespace CategoryTheory

/-! ### Linear-Map Sum Helpers and Word Evaluation -/

lemma linearMap_comp_sum {ι : Type*} {V W U : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup U] [Module ℂ U]
    (s : Finset ι) (g : W →ₗ[ℂ] U) (f : ι → V →ₗ[ℂ] W) :
    g ∘ₗ (∑ i ∈ s, f i) = ∑ i ∈ s, g ∘ₗ f i := by
  ext x
  simp [LinearMap.sum_apply, map_sum]

lemma linearMap_sum_comp {ι : Type*} {V W U : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup U] [Module ℂ U]
    (s : Finset ι) (f : ι → W →ₗ[ℂ] U) (g : V →ₗ[ℂ] W) :
    (∑ i ∈ s, f i) ∘ₗ g = ∑ i ∈ s, f i ∘ₗ g := by
  ext x
  simp [LinearMap.sum_apply]

/-- Evaluate a word `w : List (Fin r)` as an iterated composition of linear endomorphisms. -/
def wordOp {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (op : Fin r → (V →ₗ[ℂ] V)) : List (Fin r) → (V →ₗ[ℂ] V)
  | [] => LinearMap.id
  | i :: xs => op i ∘ₗ wordOp op xs

@[simp] lemma wordOp_nil {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (op : Fin r → (V →ₗ[ℂ] V)) : wordOp op [] = LinearMap.id := rfl

@[simp] lemma wordOp_cons {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (op : Fin r → (V →ₗ[ℂ] V)) (i : Fin r) (xs : List (Fin r)) :
    wordOp op (i :: xs) = op i ∘ₗ wordOp op xs := rfl

lemma wordOp_singleton {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (op : Fin r → (V →ₗ[ℂ] V)) (i : Fin r) : wordOp op [i] = op i := by
  simp [wordOp]

lemma wordOp_append {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (op : Fin r → (V →ₗ[ℂ] V)) (x y : List (Fin r)) :
    wordOp op (x ++ y) = wordOp op x ∘ₗ wordOp op y := by
  induction x with
  | nil => simp
  | cons i xs ih => simp [ih, LinearMap.comp_assoc]

/-- Linearly extend `wordOp` to degree-`ν` word functions `Word r ν → ℂ`. -/
noncomputable def wordEval {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (op : Fin r → (V →ₗ[ℂ] V)) {ν : Fin r → ℕ} :
    (Word r ν → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] V) where
  toFun f := ∑ w : Word r ν, f w • wordOp op w.1
  map_add' f g := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

lemma wordEval_apply {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (op : Fin r → (V →ₗ[ℂ] V)) {ν : Fin r → ℕ} (f : Word r ν → ℂ) :
    wordEval op f = ∑ w : Word r ν, f w • wordOp op w.1 := rfl

@[simp] lemma wordEval_single {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (op : Fin r → (V →ₗ[ℂ] V)) {ν : Fin r → ℕ} (w : Word r ν) :
    wordEval op (Pi.single w (1 : ℂ)) = wordOp op w.1 := by
  classical
  rw [wordEval_apply, Finset.sum_eq_single w]
  · simp
  · intro u _ hu; simp [Pi.single_eq_of_ne hu]
  · intro h; exact (h (Finset.mem_univ w)).elim

lemma wordEval_single_nil {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (op : Fin r → (V →ₗ[ℂ] V)) :
    wordEval op (Pi.single (nilWord r) (1 : ℂ)) = LinearMap.id := by
  simp [nilWord_val]

lemma wordEval_single_singleton {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (op : Fin r → (V →ₗ[ℂ] V)) (i : Fin r) :
    wordEval op (Pi.single (singletonWord i) (1 : ℂ)) = op i := by
  simp [singletonWord_val]

lemma wordEval_wordMul {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (op : Fin r → (V →ₗ[ℂ] V)) {ν₁ ν₂ ν : Fin r → ℕ} (hν : ν₁ + ν₂ = ν)
    (f : Word r ν₁ → ℂ) (g : Word r ν₂ → ℂ) :
    wordEval op (wordMul hν f g) = wordEval op f ∘ₗ wordEval op g := by
  classical
  rw [wordEval_apply, wordEval_apply, wordEval_apply, linearMap_sum_comp]
  simp only [wordMul_apply, Finset.sum_smul, LinearMap.smul_comp, linearMap_comp_sum,
    LinearMap.comp_smul, Finset.smul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Word r ν)))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Word r ν)))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  let z : Word r ν := ⟨x.1 ++ y.1, by rw [wordDeg_append, x.2, y.2, hν]⟩
  rw [Finset.sum_eq_single z]
  · simp [z, wordOp_append, smul_smul]
  · intro w _ hw
    have hne : x.1 ++ y.1 ≠ w.1 := fun h ↦ hw (Subtype.ext h.symm)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ z)).elim

lemma wordOp_comp_eq_of_comm {r : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (op₁ : Fin r → (V →ₗ[ℂ] V)) (op₂ : Fin r → (W →ₗ[ℂ] W))
    (φ : V →ₗ[ℂ] W) (h : ∀ i, φ ∘ₗ op₁ i = op₂ i ∘ₗ φ) (w : List (Fin r)) :
    φ ∘ₗ wordOp op₁ w = wordOp op₂ w ∘ₗ φ := by
  induction w with
  | nil => simp
  | cons i xs ih =>
    simp only [wordOp_cons, ← LinearMap.comp_assoc, h i]
    rw [LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]

lemma wordEval_comp_eq_of_comm {r : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (op₁ : Fin r → (V →ₗ[ℂ] V)) (op₂ : Fin r → (W →ₗ[ℂ] W))
    (φ : V →ₗ[ℂ] W) (h : ∀ i, φ ∘ₗ op₁ i = op₂ i ∘ₗ φ) {ν : Fin r → ℕ} (f : Word r ν → ℂ) :
    φ ∘ₗ wordEval op₁ f = wordEval op₂ f ∘ₗ φ := by
  simp only [wordEval_apply, linearMap_comp_sum, linearMap_sum_comp, LinearMap.comp_smul,
    LinearMap.smul_comp]
  exact Finset.sum_congr rfl fun w _ ↦ congrArg (f w • ·) (wordOp_comp_eq_of_comm op₁ op₂ φ h w.1)

/-- Finite-dimensional type-1 weight module over $U_q(\mathfrak{so}_{2r})$ at $q = e^{\pi i t}$. -/
structure SoEvenMod (r : ℕ) (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0) : Type 1 where
  /-- Underlying `ℂ`-vector space. -/
  carrier : Type 0
  [addCommGroup : AddCommGroup carrier]
  [module : Module ℂ carrier]
  [finiteDimensional : FiniteDimensional ℂ carrier]
  /-- Finite support containing all nonzero weight spaces. -/
  wtSupp : Finset (SoEvenWt r)
  /-- Weight-space projection operators. -/
  wtProj : SoEvenWt r → (carrier →ₗ[ℂ] carrier)
  wtProj_idem : ∀ w, wtProj w ∘ₗ wtProj w = wtProj w
  wtProj_orth : ∀ w₁ w₂, w₁ ≠ w₂ → wtProj w₁ ∘ₗ wtProj w₂ = 0
  wtProj_eq_zero_of_notMem : ∀ w, w ∉ wtSupp → wtProj w = 0
  sum_wtProj : ∑ w ∈ wtSupp, wtProj w = LinearMap.id
  /-- Raising Chevalley generators $E_i$. -/
  opE : Fin r → (carrier →ₗ[ℂ] carrier)
  /-- Lowering Chevalley generators $F_i$. -/
  opF : Fin r → (carrier →ₗ[ℂ] carrier)
  opE_wtProj : ∀ i w, wtProj (w + soEvenSimpleRoot r i) ∘ₗ opE i = opE i ∘ₗ wtProj w
  opF_wtProj : ∀ i w, wtProj (w - soEvenSimpleRoot r i) ∘ₗ opF i = opF i ∘ₗ wtProj w
  comm_EF : ∀ i j,
    opE i ∘ₗ opF j - opF j ∘ₗ opE i =
      if i = j then
        (qDiff t)⁻¹ • (∑ w ∈ wtSupp,
          (qParam t ^ soEvenCartanPair r w i - qParam t ^ (-soEvenCartanPair r w i)) • wtProj w)
      else 0
  radE_zero : ∀ (ν : Fin r → ℕ) (f : Word r ν → ℂ),
    f ∈ lusztigRad r t ν → wordEval opE f = 0
  radF_zero : ∀ (ν : Fin r → ℕ) (f : Word r ν → ℂ),
    f ∈ lusztigRad r t ν → wordEval opF f = 0

attribute [instance] SoEvenMod.addCommGroup SoEvenMod.module SoEvenMod.finiteDimensional

namespace SoEvenMod

variable {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}

/-! ### Weight-Diagonal Operators and Universal Commutation Relations -/

/-- Diagonal operator acting on each weight space $X_w$ by scalar `f w`. -/
noncomputable def wtDiag (X : SoEvenMod r hr t ht) (f : SoEvenWt r → ℂ) :
    X.carrier →ₗ[ℂ] X.carrier :=
  ∑ w ∈ X.wtSupp, f w • X.wtProj w

lemma wtDiag_def (X : SoEvenMod r hr t ht) (f : SoEvenWt r → ℂ) :
    X.wtDiag f = ∑ w ∈ X.wtSupp, f w • X.wtProj w := rfl

lemma wtDiag_eq_sum_of_subset (X : SoEvenMod r hr t ht) (f : SoEvenWt r → ℂ)
    {s : Finset (SoEvenWt r)} (hs : X.wtSupp ⊆ s) :
    X.wtDiag f = ∑ w ∈ s, f w • X.wtProj w := by
  rw [wtDiag_def]
  refine Finset.sum_subset hs fun w _ hw ↦ ?_
  rw [X.wtProj_eq_zero_of_notMem w hw, smul_zero]

@[simp] lemma wtDiag_one (X : SoEvenMod r hr t ht) :
    X.wtDiag (fun _ ↦ 1) = LinearMap.id := by
  simp [wtDiag_def, X.sum_wtProj]

lemma wtDiag_add (X : SoEvenMod r hr t ht) (f g : SoEvenWt r → ℂ) :
    X.wtDiag (fun w ↦ f w + g w) = X.wtDiag f + X.wtDiag g := by
  simp only [wtDiag_def, add_smul, Finset.sum_add_distrib]

lemma wtDiag_sub (X : SoEvenMod r hr t ht) (f g : SoEvenWt r → ℂ) :
    X.wtDiag (fun w ↦ f w - g w) = X.wtDiag f - X.wtDiag g := by
  simp only [wtDiag_def, sub_smul, Finset.sum_sub_distrib]

lemma wtDiag_comp_wtProj (X : SoEvenMod r hr t ht) (f : SoEvenWt r → ℂ) (w : SoEvenWt r) :
    X.wtDiag f ∘ₗ X.wtProj w = f w • X.wtProj w := by
  rw [wtDiag_def, linearMap_sum_comp]
  by_cases hw : w ∈ X.wtSupp
  · rw [Finset.sum_eq_single w]
    · rw [LinearMap.smul_comp, X.wtProj_idem]
    · intro u _ hu; rw [LinearMap.smul_comp, X.wtProj_orth u w hu, smul_zero]
    · intro h; exact (h hw).elim
  · rw [X.wtProj_eq_zero_of_notMem w hw, smul_zero]
    exact Finset.sum_eq_zero fun u _ ↦ by simp

lemma wtProj_comp_wtDiag (X : SoEvenMod r hr t ht) (f : SoEvenWt r → ℂ) (w : SoEvenWt r) :
    X.wtProj w ∘ₗ X.wtDiag f = f w • X.wtProj w := by
  rw [wtDiag_def, linearMap_comp_sum]
  by_cases hw : w ∈ X.wtSupp
  · rw [Finset.sum_eq_single w]
    · rw [LinearMap.comp_smul, X.wtProj_idem]
    · intro u _ hu; rw [LinearMap.comp_smul, X.wtProj_orth w u hu.symm, smul_zero]
    · intro h; exact (h hw).elim
  · rw [X.wtProj_eq_zero_of_notMem w hw, smul_zero]
    exact Finset.sum_eq_zero fun u _ ↦ by simp

lemma wtDiag_comp_wtDiag (X : SoEvenMod r hr t ht) (f g : SoEvenWt r → ℂ) :
    X.wtDiag f ∘ₗ X.wtDiag g = X.wtDiag (fun w ↦ f w * g w) := by
  conv_lhs => rw [wtDiag_def (f := g)]
  rw [linearMap_comp_sum]
  conv_rhs => rw [wtDiag_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [LinearMap.comp_smul, wtDiag_comp_wtProj, smul_smul, mul_comm]

lemma wtDiag_apply_of_wtProj (X : SoEvenMod r hr t ht) (f : SoEvenWt r → ℂ)
    {w : SoEvenWt r} {x : X.carrier} (hx : X.wtProj w x = x) :
    X.wtDiag f x = f w • x := by
  calc X.wtDiag f x = (X.wtDiag f ∘ₗ X.wtProj w) x := by simp [hx]
    _ = f w • X.wtProj w x := by rw [wtDiag_comp_wtProj]; rfl
    _ = f w • x := by rw [hx]

lemma wtDiag_comp_opE (X : SoEvenMod r hr t ht) (f : SoEvenWt r → ℂ) (i : Fin r) :
    X.wtDiag f ∘ₗ X.opE i = X.opE i ∘ₗ X.wtDiag (fun w ↦ f (w + soEvenSimpleRoot r i)) := by
  have h1 : X.wtDiag f ∘ₗ X.opE i = (X.wtDiag f ∘ₗ X.opE i) ∘ₗ ∑ w ∈ X.wtSupp, X.wtProj w := by
    rw [X.sum_wtProj, LinearMap.comp_id]
  rw [h1, linearMap_comp_sum]
  conv_rhs => rw [wtDiag_def, linearMap_comp_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [LinearMap.comp_assoc, ← X.opE_wtProj i w, ← LinearMap.comp_assoc, wtDiag_comp_wtProj,
    LinearMap.smul_comp, X.opE_wtProj i w, LinearMap.comp_smul]

lemma wtDiag_comp_opF (X : SoEvenMod r hr t ht) (f : SoEvenWt r → ℂ) (i : Fin r) :
    X.wtDiag f ∘ₗ X.opF i = X.opF i ∘ₗ X.wtDiag (fun w ↦ f (w - soEvenSimpleRoot r i)) := by
  have h1 : X.wtDiag f ∘ₗ X.opF i = (X.wtDiag f ∘ₗ X.opF i) ∘ₗ ∑ w ∈ X.wtSupp, X.wtProj w := by
    rw [X.sum_wtProj, LinearMap.comp_id]
  rw [h1, linearMap_comp_sum]
  conv_rhs => rw [wtDiag_def, linearMap_comp_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [LinearMap.comp_assoc, ← X.opF_wtProj i w, ← LinearMap.comp_assoc, wtDiag_comp_wtProj,
    LinearMap.smul_comp, X.opF_wtProj i w, LinearMap.comp_smul]

/-- Cartan group-like operator $K_i$ acting on $X_w$ by $q^{\langle w, \alpha_i \rangle}$. -/
noncomputable def opK (X : SoEvenMod r hr t ht) (i : Fin r) : X.carrier →ₗ[ℂ] X.carrier :=
  X.wtDiag (fun w ↦ qParam t ^ soEvenCartanPair r w i)

lemma opK_def (X : SoEvenMod r hr t ht) (i : Fin r) :
    X.opK i = X.wtDiag (fun w ↦ qParam t ^ soEvenCartanPair r w i) := rfl

/-- Inverse Cartan operator $K_i^{-1}$ acting on $X_w$ by $q^{-\langle w, \alpha_i \rangle}$. -/
noncomputable def opKInv (X : SoEvenMod r hr t ht) (i : Fin r) : X.carrier →ₗ[ℂ] X.carrier :=
  X.wtDiag (fun w ↦ qParam t ^ (-soEvenCartanPair r w i))

lemma opKInv_def (X : SoEvenMod r hr t ht) (i : Fin r) :
    X.opKInv i = X.wtDiag (fun w ↦ qParam t ^ (-soEvenCartanPair r w i)) := rfl

/-- Degree Cartan operator $K_\nu$ acting on $X_w$ by
$\zeta^{\langle w, \mathrm{degWt}(\nu) \rangle_4}$. -/
noncomputable def opKDeg (X : SoEvenMod r hr t ht) (ν : Fin r → ℕ) : X.carrier →ₗ[ℂ] X.carrier :=
  X.wtDiag (fun w ↦ qZeta t ^ soEvenInner4 w.1 (degWt r ν).1)

lemma opKDeg_def (X : SoEvenMod r hr t ht) (ν : Fin r → ℕ) :
    X.opKDeg ν = X.wtDiag (fun w ↦ qZeta t ^ soEvenInner4 w.1 (degWt r ν).1) := rfl

/-- Inverse degree Cartan operator $K_\nu^{-1}$. -/
noncomputable def opKDegInv (X : SoEvenMod r hr t ht) (ν : Fin r → ℕ) :
    X.carrier →ₗ[ℂ] X.carrier :=
  X.wtDiag (fun w ↦ qZeta t ^ (-soEvenInner4 w.1 (degWt r ν).1))

lemma opKDegInv_def (X : SoEvenMod r hr t ht) (ν : Fin r → ℕ) :
    X.opKDegInv ν = X.wtDiag (fun w ↦ qZeta t ^ (-soEvenInner4 w.1 (degWt r ν).1)) := rfl

/-- Pivotal element $K_{2\rho}$ acting on $X_w$ by $\zeta^{\langle w, 4\rho \rangle_4}$. -/
noncomputable def opK2Rho (X : SoEvenMod r hr t ht) : X.carrier →ₗ[ℂ] X.carrier :=
  X.wtDiag (fun w ↦ qZeta t ^ soEvenInner4 w.1 (soEvenFourRho r).1)

lemma opK2Rho_def (X : SoEvenMod r hr t ht) :
    X.opK2Rho = X.wtDiag (fun w ↦ qZeta t ^ soEvenInner4 w.1 (soEvenFourRho r).1) := rfl

/-- Inverse pivotal element $K_{2\rho}^{-1}$. -/
noncomputable def opK2RhoInv (X : SoEvenMod r hr t ht) : X.carrier →ₗ[ℂ] X.carrier :=
  X.wtDiag (fun w ↦ qZeta t ^ (-soEvenInner4 w.1 (soEvenFourRho r).1))

lemma opK2RhoInv_def (X : SoEvenMod r hr t ht) :
    X.opK2RhoInv = X.wtDiag (fun w ↦ qZeta t ^ (-soEvenInner4 w.1 (soEvenFourRho r).1)) := rfl

@[simp] lemma opK_comp_opKInv (X : SoEvenMod r hr t ht) (i : Fin r) :
    X.opK i ∘ₗ X.opKInv i = LinearMap.id := by
  rw [opK_def, opKInv_def, wtDiag_comp_wtDiag]
  have h : (fun w ↦ qParam t ^ soEvenCartanPair r w i * qParam t ^ (-soEvenCartanPair r w i)) =
      fun _ ↦ (1 : ℂ) := by
    funext w; rw [← zpow_add₀ (qParam_ne_zero t)]; simp
  rw [h, wtDiag_one]

@[simp] lemma opKInv_comp_opK (X : SoEvenMod r hr t ht) (i : Fin r) :
    X.opKInv i ∘ₗ X.opK i = LinearMap.id := by
  rw [opK_def, opKInv_def, wtDiag_comp_wtDiag]
  have h : (fun w ↦ qParam t ^ (-soEvenCartanPair r w i) * qParam t ^ soEvenCartanPair r w i) =
      fun _ ↦ (1 : ℂ) := by
    funext w; rw [← zpow_add₀ (qParam_ne_zero t)]; simp
  rw [h, wtDiag_one]

@[simp] lemma opKDeg_zero (X : SoEvenMod r hr t ht) :
    X.opKDeg 0 = LinearMap.id := by
  simp [opKDeg_def, degWt_zero, soEvenInner4_zero_right]

@[simp] lemma opKDegInv_zero (X : SoEvenMod r hr t ht) :
    X.opKDegInv 0 = LinearMap.id := by
  simp [opKDegInv_def, degWt_zero, soEvenInner4_zero_right]

lemma opKDeg_single (X : SoEvenMod r hr t ht) (i : Fin r) :
    X.opKDeg (Pi.single i 1) = X.opK i := by
  simp only [opKDeg_def, opK_def, degWt_single, soEvenInner4_simpleRoot hr, qZeta_zpow_four_mul]

lemma opKDegInv_single (X : SoEvenMod r hr t ht) (i : Fin r) :
    X.opKDegInv (Pi.single i 1) = X.opKInv i := by
  simp only [opKDegInv_def, opKInv_def, degWt_single, soEvenInner4_simpleRoot hr]
  congr 1; funext w
  rw [show -(4 * soEvenCartanPair r w i) = 4 * (-soEvenCartanPair r w i) by ring,
    qZeta_zpow_four_mul]

lemma opKDeg_add (X : SoEvenMod r hr t ht) (ν₁ ν₂ : Fin r → ℕ) :
    X.opKDeg (ν₁ + ν₂) = X.opKDeg ν₁ ∘ₗ X.opKDeg ν₂ := by
  simp only [opKDeg_def, wtDiag_comp_wtDiag]
  congr 1; funext w
  rw [degWt_add, AddSubgroup.coe_add, soEvenInner4_add_right, zpow_add₀ (qZeta_ne_zero t)]

lemma opKDegInv_add (X : SoEvenMod r hr t ht) (ν₁ ν₂ : Fin r → ℕ) :
    X.opKDegInv (ν₁ + ν₂) = X.opKDegInv ν₁ ∘ₗ X.opKDegInv ν₂ := by
  simp only [opKDegInv_def, wtDiag_comp_wtDiag]
  congr 1; funext w
  rw [degWt_add, AddSubgroup.coe_add, soEvenInner4_add_right, neg_add, zpow_add₀ (qZeta_ne_zero t)]

@[simp] lemma opKDeg_comp_opKDegInv (X : SoEvenMod r hr t ht) (ν : Fin r → ℕ) :
    X.opKDeg ν ∘ₗ X.opKDegInv ν = LinearMap.id := by
  rw [opKDeg_def, opKDegInv_def, wtDiag_comp_wtDiag]
  have h : (fun w : SoEvenWt r ↦ qZeta t ^ soEvenInner4 w.1 (degWt r ν).1 *
      qZeta t ^ (-soEvenInner4 w.1 (degWt r ν).1)) = fun _ ↦ (1 : ℂ) := by
    funext w; rw [← zpow_add₀ (qZeta_ne_zero t)]; simp
  rw [h, wtDiag_one]

@[simp] lemma opKDegInv_comp_opKDeg (X : SoEvenMod r hr t ht) (ν : Fin r → ℕ) :
    X.opKDegInv ν ∘ₗ X.opKDeg ν = LinearMap.id := by
  rw [opKDeg_def, opKDegInv_def, wtDiag_comp_wtDiag]
  have h : (fun w : SoEvenWt r ↦ qZeta t ^ (-soEvenInner4 w.1 (degWt r ν).1) *
      qZeta t ^ soEvenInner4 w.1 (degWt r ν).1) = fun _ ↦ (1 : ℂ) := by
    funext w; rw [← zpow_add₀ (qZeta_ne_zero t)]; simp
  rw [h, wtDiag_one]

@[simp] lemma opK2Rho_comp_opK2RhoInv (X : SoEvenMod r hr t ht) :
    X.opK2Rho ∘ₗ X.opK2RhoInv = LinearMap.id := by
  rw [opK2Rho_def, opK2RhoInv_def, wtDiag_comp_wtDiag]
  have h : (fun w : SoEvenWt r ↦ qZeta t ^ soEvenInner4 w.1 (soEvenFourRho r).1 *
      qZeta t ^ (-soEvenInner4 w.1 (soEvenFourRho r).1)) = fun _ ↦ (1 : ℂ) := by
    funext w; rw [← zpow_add₀ (qZeta_ne_zero t)]; simp
  rw [h, wtDiag_one]

@[simp] lemma opK2RhoInv_comp_opK2Rho (X : SoEvenMod r hr t ht) :
    X.opK2RhoInv ∘ₗ X.opK2Rho = LinearMap.id := by
  rw [opK2Rho_def, opK2RhoInv_def, wtDiag_comp_wtDiag]
  have h : (fun w : SoEvenWt r ↦ qZeta t ^ (-soEvenInner4 w.1 (soEvenFourRho r).1) *
      qZeta t ^ soEvenInner4 w.1 (soEvenFourRho r).1) = fun _ ↦ (1 : ℂ) := by
    funext w; rw [← zpow_add₀ (qZeta_ne_zero t)]; simp
  rw [h, wtDiag_one]

lemma opK_comp_opE (X : SoEvenMod r hr t ht) (i j : Fin r) :
    X.opK i ∘ₗ X.opE j = qParam t ^ soEvenCartanMat r i j • (X.opE j ∘ₗ X.opK i) := by
  rw [opK_def, wtDiag_comp_opE, ← LinearMap.comp_smul]
  congr 1; rw [wtDiag_def, wtDiag_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [soEvenCartanPair_add, smul_smul, ← zpow_add₀ (qParam_ne_zero t), add_comm]
  rfl

lemma opKInv_comp_opE (X : SoEvenMod r hr t ht) (i j : Fin r) :
    X.opKInv i ∘ₗ X.opE j = qParam t ^ (-soEvenCartanMat r i j) • (X.opE j ∘ₗ X.opKInv i) := by
  rw [opKInv_def, wtDiag_comp_opE, ← LinearMap.comp_smul]
  congr 1; rw [wtDiag_def, wtDiag_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [soEvenCartanPair_add, smul_smul, ← zpow_add₀ (qParam_ne_zero t)]
  congr 2; change -(soEvenCartanPair r w i + soEvenCartanMat r i j) = _; ring

lemma opE_comp_opK (X : SoEvenMod r hr t ht) (i j : Fin r) :
    X.opE j ∘ₗ X.opK i = qParam t ^ (-soEvenCartanMat r i j) • (X.opK i ∘ₗ X.opE j) := by
  rw [opK_comp_opE, smul_smul, ← zpow_add₀ (qParam_ne_zero t), neg_add_cancel, zpow_zero, one_smul]

lemma opE_comp_opKInv (X : SoEvenMod r hr t ht) (i j : Fin r) :
    X.opE j ∘ₗ X.opKInv i = qParam t ^ soEvenCartanMat r i j • (X.opKInv i ∘ₗ X.opE j) := by
  rw [opKInv_comp_opE, smul_smul, ← zpow_add₀ (qParam_ne_zero t), add_neg_cancel, zpow_zero,
    one_smul]

lemma opK_comp_opF (X : SoEvenMod r hr t ht) (i j : Fin r) :
    X.opK i ∘ₗ X.opF j = qParam t ^ (-soEvenCartanMat r i j) • (X.opF j ∘ₗ X.opK i) := by
  rw [opK_def, wtDiag_comp_opF, ← LinearMap.comp_smul]
  congr 1; rw [wtDiag_def, wtDiag_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [soEvenCartanPair_sub, smul_smul, ← zpow_add₀ (qParam_ne_zero t)]
  congr 2; change soEvenCartanPair r w i - soEvenCartanMat r i j = _; ring

lemma opKInv_comp_opF (X : SoEvenMod r hr t ht) (i j : Fin r) :
    X.opKInv i ∘ₗ X.opF j = qParam t ^ soEvenCartanMat r i j • (X.opF j ∘ₗ X.opKInv i) := by
  rw [opKInv_def, wtDiag_comp_opF, ← LinearMap.comp_smul]
  congr 1; rw [wtDiag_def, wtDiag_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [soEvenCartanPair_sub, smul_smul, ← zpow_add₀ (qParam_ne_zero t)]
  congr 2; change -(soEvenCartanPair r w i - soEvenCartanMat r i j) = _; ring

lemma opF_comp_opK (X : SoEvenMod r hr t ht) (i j : Fin r) :
    X.opF j ∘ₗ X.opK i = qParam t ^ soEvenCartanMat r i j • (X.opK i ∘ₗ X.opF j) := by
  rw [opK_comp_opF, smul_smul, ← zpow_add₀ (qParam_ne_zero t), add_neg_cancel, zpow_zero, one_smul]

lemma opF_comp_opKInv (X : SoEvenMod r hr t ht) (i j : Fin r) :
    X.opF j ∘ₗ X.opKInv i = qParam t ^ (-soEvenCartanMat r i j) • (X.opKInv i ∘ₗ X.opF j) := by
  rw [opKInv_comp_opF, smul_smul, ← zpow_add₀ (qParam_ne_zero t), neg_add_cancel, zpow_zero,
    one_smul]

lemma opK_comp_wordOp_opE (X : SoEvenMod r hr t ht) (i : Fin r) (w : List (Fin r)) :
    X.opK i ∘ₗ wordOp X.opE w =
      qParam t ^ degPair r (Pi.single i 1) (wordDeg w) • (wordOp X.opE w ∘ₗ X.opK i) := by
  induction w with
  | nil => simp
  | cons j xs ih =>
    rw [wordOp_cons, ← LinearMap.comp_assoc, opK_comp_opE, LinearMap.smul_comp,
      LinearMap.comp_assoc, ih, LinearMap.comp_smul, smul_smul, ← zpow_add₀ (qParam_ne_zero t),
      wordDeg_cons, degPair_add_right, degPair_single_single, LinearMap.comp_assoc]

lemma opKInv_comp_wordOp_opE (X : SoEvenMod r hr t ht) (i : Fin r) (w : List (Fin r)) :
    X.opKInv i ∘ₗ wordOp X.opE w =
      qParam t ^ (-degPair r (Pi.single i 1) (wordDeg w)) • (wordOp X.opE w ∘ₗ X.opKInv i) := by
  induction w with
  | nil => simp
  | cons j xs ih =>
    rw [wordOp_cons, ← LinearMap.comp_assoc, opKInv_comp_opE, LinearMap.smul_comp,
      LinearMap.comp_assoc, ih, LinearMap.comp_smul, smul_smul, ← zpow_add₀ (qParam_ne_zero t),
      wordDeg_cons, degPair_add_right, degPair_single_single, neg_add, LinearMap.comp_assoc]

lemma opK_comp_wordOp_opF (X : SoEvenMod r hr t ht) (i : Fin r) (w : List (Fin r)) :
    X.opK i ∘ₗ wordOp X.opF w =
      qParam t ^ (-degPair r (Pi.single i 1) (wordDeg w)) • (wordOp X.opF w ∘ₗ X.opK i) := by
  induction w with
  | nil => simp
  | cons j xs ih =>
    rw [wordOp_cons, ← LinearMap.comp_assoc, opK_comp_opF, LinearMap.smul_comp,
      LinearMap.comp_assoc, ih, LinearMap.comp_smul, smul_smul, ← zpow_add₀ (qParam_ne_zero t),
      wordDeg_cons, degPair_add_right, degPair_single_single, neg_add, LinearMap.comp_assoc]

lemma opKInv_comp_wordOp_opF (X : SoEvenMod r hr t ht) (i : Fin r) (w : List (Fin r)) :
    X.opKInv i ∘ₗ wordOp X.opF w =
      qParam t ^ degPair r (Pi.single i 1) (wordDeg w) • (wordOp X.opF w ∘ₗ X.opKInv i) := by
  induction w with
  | nil => simp
  | cons j xs ih =>
    rw [wordOp_cons, ← LinearMap.comp_assoc, opKInv_comp_opF, LinearMap.smul_comp,
      LinearMap.comp_assoc, ih, LinearMap.comp_smul, smul_smul, ← zpow_add₀ (qParam_ne_zero t),
      wordDeg_cons, degPair_add_right, degPair_single_single, LinearMap.comp_assoc]

lemma opK2Rho_comp_opE (X : SoEvenMod r hr t ht) (i : Fin r) :
    X.opK2Rho ∘ₗ X.opE i = qParam t ^ (2 : ℤ) • (X.opE i ∘ₗ X.opK2Rho) := by
  rw [opK2Rho_def, wtDiag_comp_opE, ← LinearMap.comp_smul]
  congr 1; rw [wtDiag_def, wtDiag_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [AddSubgroup.coe_add, soEvenInner4_add_left, soEvenInner4_comm (soEvenSimpleRoot r i).1,
    soEvenInner4_simpleRoot hr, soEvenCartanPair_fourRho hr, smul_smul,
    ← qZeta_zpow_four_mul t 2, ← zpow_add₀ (qZeta_ne_zero t)]
  congr 2; ring

lemma opK2Rho_comp_opF (X : SoEvenMod r hr t ht) (i : Fin r) :
    X.opK2Rho ∘ₗ X.opF i = qParam t ^ (-2 : ℤ) • (X.opF i ∘ₗ X.opK2Rho) := by
  rw [opK2Rho_def, wtDiag_comp_opF, ← LinearMap.comp_smul]
  congr 1; rw [wtDiag_def, wtDiag_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [AddSubgroup.coe_sub, sub_eq_add_neg, soEvenInner4_add_left, soEvenInner4_neg_left,
    soEvenInner4_comm (soEvenSimpleRoot r i).1, soEvenInner4_simpleRoot hr,
    soEvenCartanPair_fourRho hr, smul_smul, ← qZeta_zpow_four_mul t (-2),
    ← zpow_add₀ (qZeta_ne_zero t)]
  congr 2; ring

lemma comm_EF_eq (X : SoEvenMod r hr t ht) (i j : Fin r) :
    X.opE i ∘ₗ X.opF j - X.opF j ∘ₗ X.opE i =
      if i = j then (qDiff t)⁻¹ • (X.opK i - X.opKInv i) else 0 := by
  rw [X.comm_EF i j]
  split_ifs
  · congr 1
    rw [opK_def, opKInv_def, ← wtDiag_sub, wtDiag_def]
  · rfl

lemma wordOp_opE_wtProj (X : SoEvenMod r hr t ht) (xs : List (Fin r)) (w : SoEvenWt r) :
    X.wtProj (w + degWt r (wordDeg xs)) ∘ₗ wordOp X.opE xs = wordOp X.opE xs ∘ₗ X.wtProj w := by
  induction xs generalizing w with
  | nil => simp
  | cons i xs ih =>
    rw [wordDeg_cons, degWt_add, degWt_single, wordOp_cons, ← LinearMap.comp_assoc,
      show w + (soEvenSimpleRoot r i + degWt r (wordDeg xs)) =
        (w + degWt r (wordDeg xs)) + soEvenSimpleRoot r i by abel,
      X.opE_wtProj i, LinearMap.comp_assoc, ih w, LinearMap.comp_assoc]

lemma wordOp_opF_wtProj (X : SoEvenMod r hr t ht) (xs : List (Fin r)) (w : SoEvenWt r) :
    X.wtProj (w - degWt r (wordDeg xs)) ∘ₗ wordOp X.opF xs = wordOp X.opF xs ∘ₗ X.wtProj w := by
  induction xs generalizing w with
  | nil => simp
  | cons i xs ih =>
    rw [wordDeg_cons, degWt_add, degWt_single, wordOp_cons, ← LinearMap.comp_assoc,
      show w - (soEvenSimpleRoot r i + degWt r (wordDeg xs)) =
        (w - degWt r (wordDeg xs)) - soEvenSimpleRoot r i by abel,
      X.opF_wtProj i, LinearMap.comp_assoc, ih w, LinearMap.comp_assoc]

/-! ### Weight Height Bounds and Nilpotency -/

/-- Upper bound on the maximum height difference `⟨w₁ - w₂, 4ρ⟩_4 / 8` across `X.wtSupp`. -/
def wtHeightBound (X : SoEvenMod r hr t ht) : ℕ :=
  ∑ w ∈ X.wtSupp, (soEvenInner4 w.1 (soEvenFourRho r).1).natAbs * 2

lemma soEvenInner4_degWt_fourRho (hr : 2 ≤ r) (ν : Fin r → ℕ) :
    soEvenInner4 (degWt r ν).1 (soEvenFourRho r).1 = 8 * (∑ i : Fin r, (ν i : ℤ)) := by
  rw [soEvenInner4_comm, soEvenInner4_degWt hr, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [soEvenCartanPair_fourRho hr i]; ring

lemma abs_inner4_fourRho_le_half (X : SoEvenMod r hr t ht) {w : SoEvenWt r}
    (hw : w ∈ X.wtSupp) :
    (soEvenInner4 w.1 (soEvenFourRho r).1).natAbs * 2 ≤ X.wtHeightBound := by
  exact Finset.single_le_sum (f := fun u ↦ (soEvenInner4 u.1 (soEvenFourRho r).1).natAbs * 2)
    (fun _ _ ↦ Nat.zero_le _) hw

lemma wordOp_opE_eq_zero_of_gt_wtHeightBound (X : SoEvenMod r hr t ht)
    {xs : List (Fin r)} (hxs : X.wtHeightBound < xs.length) :
    wordOp X.opE xs = 0 := by
  have h1 : wordOp X.opE xs = wordOp X.opE xs ∘ₗ ∑ w ∈ X.wtSupp, X.wtProj w := by
    rw [X.sum_wtProj, LinearMap.comp_id]
  rw [h1, linearMap_comp_sum]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  rw [← wordOp_opE_wtProj]
  have hnot : w + degWt r (wordDeg xs) ∉ X.wtSupp := by
    intro hmem
    have h1 := X.abs_inner4_fourRho_le_half hw
    have h2 := X.abs_inner4_fourRho_le_half hmem
    have hlen : (∑ i : Fin r, (wordDeg xs i : ℤ)) = (xs.length : ℤ) := by
      rw [length_eq_sum_wordDeg]; simp
    have hadd : soEvenInner4 (w + degWt r (wordDeg xs)).1 (soEvenFourRho r).1 =
        soEvenInner4 w.1 (soEvenFourRho r).1 + 8 * (xs.length : ℤ) := by
      rw [AddSubgroup.coe_add, soEvenInner4_add_left, soEvenInner4_degWt_fourRho hr, hlen]
    have hbound1 : -((X.wtHeightBound : ℤ)) ≤ 2 * soEvenInner4 w.1 (soEvenFourRho r).1 := by omega
    have hbound2 : 2 * soEvenInner4 (w + degWt r (wordDeg xs)).1 (soEvenFourRho r).1 ≤
        (X.wtHeightBound : ℤ) := by omega
    omega
  rw [X.wtProj_eq_zero_of_notMem _ hnot, LinearMap.zero_comp]

lemma wordOp_opF_eq_zero_of_gt_wtHeightBound (X : SoEvenMod r hr t ht)
    {xs : List (Fin r)} (hxs : X.wtHeightBound < xs.length) :
    wordOp X.opF xs = 0 := by
  have h1 : wordOp X.opF xs = wordOp X.opF xs ∘ₗ ∑ w ∈ X.wtSupp, X.wtProj w := by
    rw [X.sum_wtProj, LinearMap.comp_id]
  rw [h1, linearMap_comp_sum]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  rw [← wordOp_opF_wtProj]
  have hnot : w - degWt r (wordDeg xs) ∉ X.wtSupp := by
    intro hmem
    have h1 := X.abs_inner4_fourRho_le_half hw
    have h2 := X.abs_inner4_fourRho_le_half hmem
    have hlen : (∑ i : Fin r, (wordDeg xs i : ℤ)) = (xs.length : ℤ) := by
      rw [length_eq_sum_wordDeg]; simp
    have hsub : soEvenInner4 (w - degWt r (wordDeg xs)).1 (soEvenFourRho r).1 =
        soEvenInner4 w.1 (soEvenFourRho r).1 - 8 * (xs.length : ℤ) := by
      rw [AddSubgroup.coe_sub, sub_eq_add_neg, soEvenInner4_add_left, soEvenInner4_neg_left,
        soEvenInner4_degWt_fourRho hr, hlen, sub_eq_add_neg]
    have hbound1 : 2 * soEvenInner4 w.1 (soEvenFourRho r).1 ≤ (X.wtHeightBound : ℤ) := by omega
    have hbound2 : -((X.wtHeightBound : ℤ)) ≤
        2 * soEvenInner4 (w - degWt r (wordDeg xs)).1 (soEvenFourRho r).1 := by omega
    omega
  rw [X.wtProj_eq_zero_of_notMem _ hnot, LinearMap.zero_comp]

/-! ### Universal Word Commutators `[E_i, F_w]` and `[E_w, F_i]` -/

private lemma sum_mapDomain_cons_wordOp {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (op : Fin r → (V →ₗ[ℂ] V)) (j : Fin r) (g : List (Fin r) →₀ ℂ) :
    ((g.mapDomain (j :: ·)).sum fun u c ↦ c • wordOp op u) =
      op j ∘ₗ (g.sum fun u c ↦ c • wordOp op u) := by
  rw [Finsupp.sum_mapDomain_index_inj (fun _ _ h ↦ (List.cons.inj h).2),
    Finsupp.sum, Finsupp.sum, linearMap_comp_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [wordOp_cons, LinearMap.comp_smul]

private lemma sum_add_wordOp {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (op : Fin r → (V →ₗ[ℂ] V)) (g₁ g₂ : List (Fin r) →₀ ℂ) :
    ((g₁ + g₂).sum fun u c ↦ c • wordOp op u) =
      (g₁.sum fun u c ↦ c • wordOp op u) + (g₂.sum fun u c ↦ c • wordOp op u) :=
  Finsupp.sum_add_index' (f := g₁) (g := g₂) (h := fun u c ↦ c • wordOp op u)
    (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)

private lemma sum_smul_wordOp {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (op : Fin r → (V →ₗ[ℂ] V)) (a : ℂ) (g : List (Fin r) →₀ ℂ) :
    ((a • g).sum fun u c ↦ c • wordOp op u) = a • (g.sum fun u c ↦ c • wordOp op u) := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [Finsupp.sum, Finsupp.sum, Finsupp.support_smul_eq ha, Finset.smul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [mul_smul]

private lemma sum_deriv_wordOp {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (op : Fin r → (V →ₗ[ℂ] V)) (i : Fin r) {ν ν' : Fin r → ℕ}
    (hν : Pi.single i 1 + ν = ν') (f : Word r ν' → ℂ)
    (D : List (Fin r) → (List (Fin r) →₀ ℂ))
    (hD : ∀ w y, y ∈ (D w).support → Pi.single i 1 + wordDeg y = wordDeg w) :
    (∑ w : Word r ν', f w • ((D w.1).sum fun u c ↦ c • wordOp op u)) =
      ∑ x : Word r ν, (∑ w : Word r ν', f w * D w.1 x.1) • wordOp op x.1 := by
  have h1 : ∀ w : Word r ν',
      ((D w.1).sum fun u c ↦ c • wordOp op u) =
        ∑ x : Word r ν, D w.1 x.1 • wordOp op x.1 := by
    intro w
    rw [Finsupp.sum]
    refine Finset.sum_bij_ne_zero (fun u hu _ ↦ ⟨u, by
        have hd := hD w.1 u hu
        rw [w.2, ← hν] at hd
        funext j; have := congrFun hd j; simp at this; omega⟩)
      (fun _ _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun x _ hnz ↦ ⟨x.1, Finsupp.mem_support_iff.mpr fun h0 ↦ by simp [h0] at hnz, hnz, rfl⟩)
      (fun _ _ _ ↦ rfl)
  simp_rw [h1, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_smul.symm

private lemma opE_comp_wordOp_opF_sub_aux {r : ℕ} {t : ℝ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (opE opF opK opKInv : Fin r → (V →ₗ[ℂ] V))
    (hcomm : ∀ i j, opE i ∘ₗ opF j - opF j ∘ₗ opE i =
      if i = j then (qDiff t)⁻¹ • (opK i - opKInv i) else 0)
    (hKwordF : ∀ i (w : List (Fin r)),
      opK i ∘ₗ wordOp opF w =
        qParam t ^ (-degPair r (wordDeg w) (Pi.single i 1)) • (wordOp opF w ∘ₗ opK i))
    (hFKinv : ∀ i j, opF j ∘ₗ opKInv i =
      qParam t ^ (-soEvenCartanMat r i j) • (opKInv i ∘ₗ opF j))
    (i : Fin r) (w : List (Fin r)) :
    opE i ∘ₗ wordOp opF w - wordOp opF w ∘ₗ opE i =
      (qDiff t)⁻¹ •
        (((rightDeriv r t i w).sum fun u c ↦ c • wordOp opF u) ∘ₗ opK i -
          opKInv i ∘ₗ ((leftDeriv r t i w).sum fun u c ↦ c • wordOp opF u)) := by
  induction w with
  | nil => simp
  | cons j xs ih =>
    have hsplit : opE i ∘ₗ wordOp opF (j :: xs) - wordOp opF (j :: xs) ∘ₗ opE i =
        (opE i ∘ₗ opF j - opF j ∘ₗ opE i) ∘ₗ wordOp opF xs +
          opF j ∘ₗ (opE i ∘ₗ wordOp opF xs - wordOp opF xs ∘ₗ opE i) := by
      simp only [wordOp_cons, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]; abel
    rw [hsplit, hcomm i j, ih, rightDeriv_cons, leftDeriv_cons]
    have hRsum : (((rightDeriv r t i xs).mapDomain (j :: ·) +
          if j = i then
            Finsupp.single xs (qParam t ^ (-degPair r (wordDeg xs) (Pi.single i 1)))
          else 0).sum fun u c ↦ c • wordOp opF u) =
        opF j ∘ₗ ((rightDeriv r t i xs).sum fun u c ↦ c • wordOp opF u) +
          if j = i then
            qParam t ^ (-degPair r (wordDeg xs) (Pi.single i 1)) • wordOp opF xs
          else 0 := by
      rw [sum_add_wordOp, sum_mapDomain_cons_wordOp]
      congr 1; split_ifs <;> simp
    have hLsum : (((if j = i then Finsupp.single xs (1 : ℂ) else 0) +
          (qParam t ^ (-soEvenCartanMat r i j)) •
            (leftDeriv r t i xs).mapDomain (j :: ·)).sum fun u c ↦ c • wordOp opF u) =
        (if j = i then wordOp opF xs else 0) +
          qParam t ^ (-soEvenCartanMat r i j) •
            (opF j ∘ₗ ((leftDeriv r t i xs).sum fun u c ↦ c • wordOp opF u)) := by
      rw [sum_add_wordOp, sum_smul_wordOp, sum_mapDomain_cons_wordOp]
      congr 1; split_ifs <;> simp
    rw [hRsum, hLsum]
    have hpull : opF j ∘ₗ opKInv i ∘ₗ ((leftDeriv r t i xs).sum fun u c ↦ c • wordOp opF u) =
        qParam t ^ (-soEvenCartanMat r i j) •
          (opKInv i ∘ₗ opF j ∘ₗ ((leftDeriv r t i xs).sum fun u c ↦ c • wordOp opF u)) := by
      rw [← LinearMap.comp_assoc, hFKinv, LinearMap.smul_comp, LinearMap.comp_assoc]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, LinearMap.smul_comp, LinearMap.comp_smul, ← smul_add]
      congr 1
      simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.add_comp, LinearMap.comp_add,
        LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.comp_assoc, hKwordF, hpull]
      abel
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte, LinearMap.zero_comp, zero_add, add_zero,
        LinearMap.comp_smul]
      congr 1
      simp only [LinearMap.comp_sub, LinearMap.comp_assoc, hpull]

/-- Universal commutator `[E_i, F_w] = (q - q⁻¹)⁻¹ (F_{r_i(w)} K_i - K_i⁻¹ F_{l_i(w)})`. -/
theorem opE_comp_wordOp_opF_sub (X : SoEvenMod r hr t ht) (i : Fin r) (w : List (Fin r)) :
    X.opE i ∘ₗ wordOp X.opF w - wordOp X.opF w ∘ₗ X.opE i =
      (qDiff t)⁻¹ •
        (((rightDeriv r t i w).sum fun u c ↦ c • wordOp X.opF u) ∘ₗ X.opK i -
          X.opKInv i ∘ₗ ((leftDeriv r t i w).sum fun u c ↦ c • wordOp X.opF u)) :=
  opE_comp_wordOp_opF_sub_aux X.opE X.opF X.opK X.opKInv X.comm_EF_eq
    (fun k u ↦ by rw [opK_comp_wordOp_opF, degPair_symm]) (opF_comp_opKInv X) i w

/-- Universal commutator `[E_w, F_i] = (q - q⁻¹)⁻¹ (K_i E_{l_i(w)} - E_{r_i(w)} K_i⁻¹)`. -/
theorem wordOp_opE_comp_opF_sub (X : SoEvenMod r hr t ht) (i : Fin r) (w : List (Fin r)) :
    wordOp X.opE w ∘ₗ X.opF i - X.opF i ∘ₗ wordOp X.opE w =
      (qDiff t)⁻¹ •
        (X.opK i ∘ₗ ((leftDeriv r t i w).sum fun u c ↦ c • wordOp X.opE u) -
          ((rightDeriv r t i w).sum fun u c ↦ c • wordOp X.opE u) ∘ₗ X.opKInv i) := by
  induction w with
  | nil => simp
  | cons j xs ih =>
    have hsplit : wordOp X.opE (j :: xs) ∘ₗ X.opF i - X.opF i ∘ₗ wordOp X.opE (j :: xs) =
        X.opE j ∘ₗ (wordOp X.opE xs ∘ₗ X.opF i - X.opF i ∘ₗ wordOp X.opE xs) +
          (X.opE j ∘ₗ X.opF i - X.opF i ∘ₗ X.opE j) ∘ₗ wordOp X.opE xs := by
      simp only [wordOp_cons, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]
      abel
    rw [hsplit, comm_EF_eq, ih, rightDeriv_cons, leftDeriv_cons]
    have hRsum : (((rightDeriv r t i xs).mapDomain (j :: ·) +
          if j = i then
            Finsupp.single xs (qParam t ^ (-degPair r (wordDeg xs) (Pi.single i 1)))
          else 0).sum fun u c ↦ c • wordOp X.opE u) =
        X.opE j ∘ₗ ((rightDeriv r t i xs).sum fun u c ↦ c • wordOp X.opE u) +
          if j = i then
            qParam t ^ (-degPair r (wordDeg xs) (Pi.single i 1)) • wordOp X.opE xs
          else 0 := by
      rw [sum_add_wordOp, sum_mapDomain_cons_wordOp]
      congr 1; split_ifs <;> simp
    have hLsum : (((if j = i then Finsupp.single xs (1 : ℂ) else 0) +
          (qParam t ^ (-soEvenCartanMat r i j)) •
            (leftDeriv r t i xs).mapDomain (j :: ·)).sum fun u c ↦ c • wordOp X.opE u) =
        (if j = i then wordOp X.opE xs else 0) +
          qParam t ^ (-soEvenCartanMat r i j) •
            (X.opE j ∘ₗ ((leftDeriv r t i xs).sum fun u c ↦ c • wordOp X.opE u)) := by
      rw [sum_add_wordOp, sum_smul_wordOp, sum_mapDomain_cons_wordOp]
      congr 1; split_ifs <;> simp
    rw [hRsum, hLsum]
    have hKpull : X.opKInv i ∘ₗ wordOp X.opE xs =
        qParam t ^ (-degPair r (wordDeg xs) (Pi.single i 1)) •
          (wordOp X.opE xs ∘ₗ X.opKInv i) := by
      rw [opKInv_comp_wordOp_opE, degPair_symm]
    have hpull : X.opE j ∘ₗ X.opK i ∘ₗ ((leftDeriv r t i xs).sum fun u c ↦ c • wordOp X.opE u) =
        qParam t ^ (-soEvenCartanMat r i j) •
          (X.opK i ∘ₗ X.opE j ∘ₗ ((leftDeriv r t i xs).sum fun u c ↦ c • wordOp X.opE u)) := by
      rw [← LinearMap.comp_assoc, opE_comp_opK X i j, LinearMap.smul_comp, LinearMap.comp_assoc]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, LinearMap.smul_comp, LinearMap.comp_smul, ← smul_add]
      congr 1
      simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.add_comp, LinearMap.comp_add,
        LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.comp_assoc, hKpull, hpull]
      abel
    · simp only [hji, ↓reduceIte, LinearMap.zero_comp, zero_add, add_zero, LinearMap.comp_smul]
      congr 1
      simp only [LinearMap.comp_sub, LinearMap.comp_assoc, hpull]

/-- Word-evaluation form of `[E_i, F_f]` when `ν i = 0` (commutes identically). -/
lemma opE_comp_wordEval_opF_of_zero (X : SoEvenMod r hr t ht) (i : Fin r)
    {ν : Fin r → ℕ} (hν : ν i = 0) (f : Word r ν → ℂ) :
    X.opE i ∘ₗ wordEval X.opF f - wordEval X.opF f ∘ₗ X.opE i = 0 := by
  simp only [wordEval_apply, linearMap_comp_sum, linearMap_sum_comp, LinearMap.comp_smul,
    LinearMap.smul_comp, ← Finset.sum_sub_distrib, ← smul_sub]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  rw [opE_comp_wordOp_opF_sub]
  have hL : leftDeriv r t i w.1 = 0 := by
    ext y; by_contra hne
    have hdeg := leftDeriv_support_deg (Finsupp.mem_support_iff.mpr hne)
    have hi := congrFun hdeg i; rw [w.2] at hi; simp [hν] at hi
  have hR : rightDeriv r t i w.1 = 0 := by
    ext y; by_contra hne
    have hdeg := rightDeriv_support_deg (Finsupp.mem_support_iff.mpr hne)
    have hi := congrFun hdeg i; rw [w.2] at hi; simp [hν] at hi
  simp [hL, hR]

/-- Word-evaluation form of `[E_i, F_f]` when `Pi.single i 1 + ν = ν'`. -/
lemma opE_comp_wordEval_opF_sub (X : SoEvenMod r hr t ht) (i : Fin r)
    {ν ν' : Fin r → ℕ} (hν : Pi.single i 1 + ν = ν') (f : Word r ν' → ℂ) :
    X.opE i ∘ₗ wordEval X.opF f - wordEval X.opF f ∘ₗ X.opE i =
      (qDiff t)⁻¹ •
        (wordEval X.opF (rightDerivMap r t i (ν := ν) f) ∘ₗ X.opK i -
          X.opKInv i ∘ₗ wordEval X.opF (leftDerivMap r t i (ν := ν) f)) := by
  simp only [wordEval_apply, linearMap_comp_sum, linearMap_sum_comp, LinearMap.comp_smul,
    LinearMap.smul_comp, ← Finset.sum_sub_distrib, ← smul_sub]
  simp_rw [opE_comp_wordOp_opF_sub, smul_comm _ (qDiff t)⁻¹, ← Finset.smul_sum]
  congr 1
  simp only [smul_sub, Finset.sum_sub_distrib]
  congr 1
  · simp_rw [← LinearMap.smul_comp]
    rw [← linearMap_sum_comp,
      sum_deriv_wordOp X.opF i hν f (rightDeriv r t i) (fun _ _ h ↦ rightDeriv_support_deg h)]
    simp only [rightDerivMap_apply, linearMap_sum_comp, LinearMap.smul_comp]
  · simp_rw [← LinearMap.comp_smul]
    rw [← linearMap_comp_sum,
      sum_deriv_wordOp X.opF i hν f (leftDeriv r t i) (fun _ _ h ↦ leftDeriv_support_deg h)]
    simp only [leftDerivMap_apply, linearMap_comp_sum, LinearMap.comp_smul]

/-- Word-evaluation form of `[E_f, F_i]` when `ν i = 0`. -/
lemma wordEval_opE_comp_opF_of_zero (X : SoEvenMod r hr t ht) (i : Fin r)
    {ν : Fin r → ℕ} (hν : ν i = 0) (f : Word r ν → ℂ) :
    wordEval X.opE f ∘ₗ X.opF i - X.opF i ∘ₗ wordEval X.opE f = 0 := by
  simp only [wordEval_apply, linearMap_comp_sum, linearMap_sum_comp, LinearMap.comp_smul,
    LinearMap.smul_comp, ← Finset.sum_sub_distrib, ← smul_sub]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  rw [wordOp_opE_comp_opF_sub]
  have hL : leftDeriv r t i w.1 = 0 := by
    ext y; by_contra hne
    have hdeg := leftDeriv_support_deg (Finsupp.mem_support_iff.mpr hne)
    have hi := congrFun hdeg i; rw [w.2] at hi; simp [hν] at hi
  have hR : rightDeriv r t i w.1 = 0 := by
    ext y; by_contra hne
    have hdeg := rightDeriv_support_deg (Finsupp.mem_support_iff.mpr hne)
    have hi := congrFun hdeg i; rw [w.2] at hi; simp [hν] at hi
  simp [hL, hR]

/-- Word-evaluation form of `[E_f, F_i]` when `Pi.single i 1 + ν = ν'`. -/
lemma wordEval_opE_comp_opF_sub (X : SoEvenMod r hr t ht) (i : Fin r)
    {ν ν' : Fin r → ℕ} (hν : Pi.single i 1 + ν = ν') (f : Word r ν' → ℂ) :
    wordEval X.opE f ∘ₗ X.opF i - X.opF i ∘ₗ wordEval X.opE f =
      (qDiff t)⁻¹ •
        (X.opK i ∘ₗ wordEval X.opE (leftDerivMap r t i (ν := ν) f) -
          wordEval X.opE (rightDerivMap r t i (ν := ν) f) ∘ₗ X.opKInv i) := by
  simp only [wordEval_apply, linearMap_comp_sum, linearMap_sum_comp, LinearMap.comp_smul,
    LinearMap.smul_comp, ← Finset.sum_sub_distrib, ← smul_sub]
  simp_rw [wordOp_opE_comp_opF_sub, smul_comm _ (qDiff t)⁻¹, ← Finset.smul_sum]
  congr 1
  simp only [smul_sub, Finset.sum_sub_distrib]
  congr 1
  · simp_rw [← LinearMap.comp_smul]
    rw [← linearMap_comp_sum,
      sum_deriv_wordOp X.opE i hν f (leftDeriv r t i) (fun _ _ h ↦ leftDeriv_support_deg h)]
    simp only [leftDerivMap_apply, linearMap_comp_sum, LinearMap.comp_smul]
  · simp_rw [← LinearMap.smul_comp]
    rw [← linearMap_sum_comp,
      sum_deriv_wordOp X.opE i hν f (rightDeriv r t i) (fun _ _ h ↦ rightDeriv_support_deg h)]
    simp only [rightDerivMap_apply, linearMap_sum_comp, LinearMap.smul_comp]

end SoEvenMod

/-! ### Universal Radical Vanishing Criterion (for Minuscule Representations) -/

/-- General radical vanishing criterion for `opF`: on any finite-dimensional weight space with
raising/lowering operators satisfying `comm_EF` whose only vector annihilated by all `opE i`
lies at a unique highest weight `hw`, every element of `lusztigRad r t ν` acts as `0`. -/
theorem radF_zero_of_unique_hw {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : qDiff t ≠ 0)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (wtSupp : Finset (SoEvenWt r)) (wtProj : SoEvenWt r → (V →ₗ[ℂ] V))
    (wtProj_idem : ∀ w, wtProj w ∘ₗ wtProj w = wtProj w)
    (wtProj_orth : ∀ w₁ w₂, w₁ ≠ w₂ → wtProj w₁ ∘ₗ wtProj w₂ = 0)
    (wtProj_zero : ∀ w, w ∉ wtSupp → wtProj w = 0)
    (sum_wtProj : ∑ w ∈ wtSupp, wtProj w = LinearMap.id)
    (opE opF : Fin r → (V →ₗ[ℂ] V))
    (opE_wt : ∀ i w, wtProj (w + soEvenSimpleRoot r i) ∘ₗ opE i = opE i ∘ₗ wtProj w)
    (opF_wt : ∀ i w, wtProj (w - soEvenSimpleRoot r i) ∘ₗ opF i = opF i ∘ₗ wtProj w)
    (comm_EF : ∀ i j, opE i ∘ₗ opF j - opF j ∘ₗ opE i =
      if i = j then (qDiff t)⁻¹ • (∑ w ∈ wtSupp,
        (qParam t ^ soEvenCartanPair r w i - qParam t ^ (-soEvenCartanPair r w i)) • wtProj w)
      else 0)
    (hw : SoEvenWt r)
    (hmax : ∀ w ∈ wtSupp, soEvenInner4 w.1 (soEvenFourRho r).1 ≤
      soEvenInner4 hw.1 (soEvenFourRho r).1)
    (huniq : ∀ w ∈ wtSupp, w ≠ hw → ∀ x : V, wtProj w x = x →
      (∀ i : Fin r, opE i x = 0) → x = 0)
    (ν : Fin r → ℕ) (f : Word r ν → ℂ) (hf : f ∈ lusztigRad r t ν) :
    wordEval opF f = 0 := by
  let opK : Fin r → (V →ₗ[ℂ] V) := fun i ↦
    ∑ w ∈ wtSupp, qParam t ^ soEvenCartanPair r w i • wtProj w
  let opKInv : Fin r → (V →ₗ[ℂ] V) := fun i ↦
    ∑ w ∈ wtSupp, qParam t ^ (-soEvenCartanPair r w i) • wtProj w
  have hK_wt : ∀ (g : SoEvenWt r → ℂ) (w : SoEvenWt r),
      (∑ u ∈ wtSupp, g u • wtProj u) ∘ₗ wtProj w = g w • wtProj w := by
    intro g w; rw [linearMap_sum_comp]
    by_cases hmem : w ∈ wtSupp
    · rw [Finset.sum_eq_single w]
      · rw [LinearMap.smul_comp, wtProj_idem]
      · intro u _ hu; rw [LinearMap.smul_comp, wtProj_orth u w hu, smul_zero]
      · intro h; exact (h hmem).elim
    · rw [wtProj_zero w hmem, smul_zero]
      exact Finset.sum_eq_zero fun u _ ↦ by simp
  have hKF : ∀ i j, opK i ∘ₗ opF j = qParam t ^ (-soEvenCartanMat r i j) • (opF j ∘ₗ opK i) := by
    intro i j
    have h1 : opK i ∘ₗ opF j = (opK i ∘ₗ opF j) ∘ₗ ∑ w ∈ wtSupp, wtProj w := by
      rw [sum_wtProj, LinearMap.comp_id]
    rw [h1, linearMap_comp_sum, ← LinearMap.comp_smul]
    simp only [opK, linearMap_comp_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [LinearMap.comp_assoc, ← opF_wt j w, ← LinearMap.comp_assoc, hK_wt, LinearMap.smul_comp,
      opF_wt j w, LinearMap.comp_smul, LinearMap.comp_smul, smul_smul, soEvenCartanPair_sub,
      ← zpow_add₀ (qParam_ne_zero t)]
    congr 2; change soEvenCartanPair r w i - soEvenCartanMat r i j = _; ring
  have hFKinv : ∀ i j, opF j ∘ₗ opKInv i =
      qParam t ^ (-soEvenCartanMat r i j) • (opKInv i ∘ₗ opF j) := by
    intro i j
    have hinv : opKInv i ∘ₗ opF j =
        qParam t ^ soEvenCartanMat r i j • (opF j ∘ₗ opKInv i) := by
      have h1 : opKInv i ∘ₗ opF j = (opKInv i ∘ₗ opF j) ∘ₗ ∑ w ∈ wtSupp, wtProj w := by
        rw [sum_wtProj, LinearMap.comp_id]
      rw [h1, linearMap_comp_sum, ← LinearMap.comp_smul]
      simp only [opKInv, linearMap_comp_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [LinearMap.comp_assoc, ← opF_wt j w, ← LinearMap.comp_assoc, hK_wt, LinearMap.smul_comp,
        opF_wt j w, LinearMap.comp_smul, LinearMap.comp_smul, smul_smul, soEvenCartanPair_sub,
        ← zpow_add₀ (qParam_ne_zero t)]
      congr 2; change -(soEvenCartanPair r w i - soEvenCartanMat r i j) = _; ring
    rw [hinv, smul_smul, ← zpow_add₀ (qParam_ne_zero t), neg_add_cancel, zpow_zero, one_smul]
  have hKwordF : ∀ i (w : List (Fin r)),
      opK i ∘ₗ wordOp opF w =
        qParam t ^ (-degPair r (wordDeg w) (Pi.single i 1)) • (wordOp opF w ∘ₗ opK i) := by
    intro i w; induction w with
    | nil => simp
    | cons j xs ih =>
      rw [wordOp_cons, ← LinearMap.comp_assoc, hKF, LinearMap.smul_comp, LinearMap.comp_assoc,
        ih, LinearMap.comp_smul, smul_smul, ← zpow_add₀ (qParam_ne_zero t), wordDeg_cons,
        degPair_add_left, degPair_single_single, soEvenCartanMat_symm r j i, neg_add,
        LinearMap.comp_assoc]
  have hcomm_aux : ∀ i j, opE i ∘ₗ opF j - opF j ∘ₗ opE i =
      if i = j then (qDiff t)⁻¹ • (opK i - opKInv i) else 0 := by
    intro i j; rw [comm_EF i j]
    split_ifs
    · congr 1; simp only [sub_smul, Finset.sum_sub_distrib, opK, opKInv]
    · rfl
  have hcommW := SoEvenMod.opE_comp_wordOp_opF_sub_aux opE opF opK opKInv hcomm_aux hKwordF hFKinv
  have hwtF : ∀ (xs : List (Fin r)) (w : SoEvenWt r),
      wtProj (w - degWt r (wordDeg xs)) ∘ₗ wordOp opF xs = wordOp opF xs ∘ₗ wtProj w := by
    intro xs; induction xs with
    | nil => intro w; simp
    | cons i xs ih =>
      intro w
      rw [wordDeg_cons, degWt_add, degWt_single, wordOp_cons, ← LinearMap.comp_assoc,
        show w - (soEvenSimpleRoot r i + degWt r (wordDeg xs)) =
          (w - degWt r (wordDeg xs)) - soEvenSimpleRoot r i by abel,
        opF_wt i, LinearMap.comp_assoc, ih w, LinearMap.comp_assoc]
  have hmain : ∀ n : ℕ, ∀ (ν : Fin r → ℕ), ∑ i : Fin r, ν i = n →
      ∀ (f : Word r ν → ℂ), f ∈ lusztigRad r t ν → wordEval opF f = 0 := by
    intro n
    induction n with
    | zero =>
      intro ν hν f hf
      have hν0 : ν = 0 := by
        funext i
        have := Finset.single_le_sum (f := ν) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        simp only [Pi.zero_apply]; omega
      subst hν0
      have h0 := (mem_lusztigRad_iff r t 0 f).mp hf (Pi.single (nilWord r) 1)
      rw [lusztigForm_single_right, Finset.sum_eq_single (nilWord r)] at h0
      · simp only [nilWord_val, lusztigPair_nil_nil, mul_one] at h0
        rw [wordEval_apply, Finset.sum_eq_single (nilWord r)]
        · simp [h0]
        · intro w _ hw'; exact (hw' (word_zero_eq_nil w)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro w _ hw'; exact (hw' (word_zero_eq_nil w)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    | succ n ih =>
      intro ν hν f hf
      have hcommE : ∀ i : Fin r, opE i ∘ₗ wordEval opF f = wordEval opF f ∘ₗ opE i := by
        intro i
        apply sub_eq_zero.mp
        by_cases hni : ν i = 0
        · simp only [wordEval_apply, linearMap_comp_sum, linearMap_sum_comp, LinearMap.comp_smul,
            LinearMap.smul_comp, ← Finset.sum_sub_distrib, ← smul_sub]
          refine Finset.sum_eq_zero fun w _ ↦ ?_
          rw [hcommW]
          have hL : leftDeriv r t i w.1 = 0 := by
            ext y; by_contra hne
            have hdeg := leftDeriv_support_deg (Finsupp.mem_support_iff.mpr hne)
            have hi := congrFun hdeg i; rw [w.2] at hi; simp [hni] at hi
          have hR : rightDeriv r t i w.1 = 0 := by
            ext y; by_contra hne
            have hdeg := rightDeriv_support_deg (Finsupp.mem_support_iff.mpr hne)
            have hi := congrFun hdeg i; rw [w.2] at hi; simp [hni] at hi
          simp [hL, hR]
        · let ν' : Fin r → ℕ := Function.update ν i (ν i - 1)
          have hadd : Pi.single i 1 + ν' = ν := by
            funext j; by_cases hj : j = i
            · subst hj; simp [ν']; omega
            · simp [ν', hj]
          have hadd' : ν' + Pi.single i 1 = ν := by rw [add_comm, hadd]
          have hsum' : ∑ j : Fin r, ν' j = n := by
            have := congrArg (fun g : Fin r → ℕ ↦ ∑ j : Fin r, g j) hadd
            simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
              Finset.mem_univ, ↓reduceIte] at this
            omega
          have hL0 : wordEval opF (leftDerivMap r t i (ν := ν') f) = 0 :=
            ih ν' hsum' _ (leftDerivMap_mem_lusztigRad ht i hadd hf)
          have hR0 : wordEval opF (rightDerivMap r t i (ν := ν') f) = 0 :=
            ih ν' hsum' _ (rightDerivMap_mem_lusztigRad ht i hadd' hf)
          simp only [wordEval_apply, linearMap_comp_sum, linearMap_sum_comp, LinearMap.comp_smul,
            LinearMap.smul_comp, ← Finset.sum_sub_distrib, ← smul_sub]
          simp_rw [hcommW, smul_comm _ (qDiff t)⁻¹, ← Finset.smul_sum]
          rw [smul_eq_zero]; right
          simp only [smul_sub, Finset.sum_sub_distrib]
          have hRpart : (∑ w : Word r ν,
              f w • (((rightDeriv r t i w.1).sum fun u c ↦ c • wordOp opF u) ∘ₗ opK i)) = 0 := by
            simp_rw [← LinearMap.smul_comp]
            rw [← linearMap_sum_comp,
              SoEvenMod.sum_deriv_wordOp opF i hadd f (rightDeriv r t i)
                (fun _ _ h ↦ rightDeriv_support_deg h)]
            have hReq : (∑ x : Word r ν', (∑ w : Word r ν, f w * rightDeriv r t i w.1 x.1) •
                wordOp opF x.1) = wordEval opF (rightDerivMap r t i (ν := ν') f) := by
              simp only [wordEval_apply, rightDerivMap_apply]
            rw [hReq, hR0, LinearMap.zero_comp]
          have hLpart : (∑ w : Word r ν,
              f w • (opKInv i ∘ₗ ((leftDeriv r t i w.1).sum fun u c ↦ c • wordOp opF u))) = 0 := by
            simp_rw [← LinearMap.comp_smul]
            rw [← linearMap_comp_sum,
              SoEvenMod.sum_deriv_wordOp opF i hadd f (leftDeriv r t i)
                (fun _ _ h ↦ leftDeriv_support_deg h)]
            have hLeq : (∑ x : Word r ν', (∑ w : Word r ν, f w * leftDeriv r t i w.1 x.1) •
                wordOp opF x.1) = wordEval opF (leftDerivMap r t i (ν := ν') f) := by
              simp only [wordEval_apply, leftDerivMap_apply]
            rw [hLeq, hL0, LinearMap.comp_zero]
          rw [hRpart, hLpart, sub_self]
      have hTw : ∀ w : SoEvenWt r,
          wtProj (w - degWt r ν) ∘ₗ wordEval opF f = wordEval opF f ∘ₗ wtProj w := by
        intro w
        simp only [wordEval_apply, linearMap_comp_sum, linearMap_sum_comp, LinearMap.comp_smul,
          LinearMap.smul_comp]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        congr 1; simpa only [u.2] using hwtF u.1 w
      have hdepth : ∀ d : ℕ, ∀ w ∈ wtSupp,
          soEvenInner4 hw.1 (soEvenFourRho r).1 - soEvenInner4 w.1 (soEvenFourRho r).1 ≤ (d : ℤ) →
          wordEval opF f ∘ₗ wtProj w = 0 := by
        intro d
        induction d using Nat.strong_induction_on with
        | ind d ihd =>
          intro w hwmem hdist
          ext x
          simp only [LinearMap.comp_apply, LinearMap.zero_apply]
          let y := wordEval opF f (wtProj w x)
          change y = 0
          have hy_wt : wtProj (w - degWt r ν) y = y := by
            calc wtProj (w - degWt r ν) y
                  = (wtProj (w - degWt r ν) ∘ₗ wordEval opF f) (wtProj w x) := rfl
              _ = (wordEval opF f ∘ₗ wtProj w) (wtProj w x) := by rw [hTw w]
              _ = wordEval opF f ((wtProj w ∘ₗ wtProj w) x) := rfl
              _ = y := by rw [wtProj_idem]
          by_cases hmem : w - degWt r ν ∈ wtSupp
          · have hne : w - degWt r ν ≠ hw := by
              intro heq
              have hle := hmax w hwmem
              have hdeg : soEvenInner4 (degWt r ν).1 (soEvenFourRho r).1 =
                  8 * ((n + 1 : ℕ) : ℤ) := by
                rw [SoEvenMod.soEvenInner4_degWt_fourRho hr ν]
                congr 1; exact_mod_cast hν
              have hval := congrArg (fun u : SoEvenWt r ↦ soEvenInner4 u.1 (soEvenFourRho r).1) heq
              rw [AddSubgroup.coe_sub, sub_eq_add_neg, soEvenInner4_add_left,
                soEvenInner4_neg_left, hdeg] at hval
              omega
            refine huniq (w - degWt r ν) hmem hne y hy_wt fun i ↦ ?_
            calc opE i y = (opE i ∘ₗ wordEval opF f) (wtProj w x) := rfl
              _ = wordEval opF f (opE i (wtProj w x)) := by rw [hcommE i]; rfl
              _ = wordEval opF f (wtProj (w + soEvenSimpleRoot r i) (opE i x)) := by
                    congr 1
                    exact congrArg (fun L : V →ₗ[ℂ] V ↦ L x) (opE_wt i w).symm
              _ = (wordEval opF f ∘ₗ wtProj (w + soEvenSimpleRoot r i)) (opE i x) := rfl
              _ = 0 := by
                    by_cases hup : w + soEvenSimpleRoot r i ∈ wtSupp
                    · have h8 : soEvenInner4 (w + soEvenSimpleRoot r i).1 (soEvenFourRho r).1 =
                          soEvenInner4 w.1 (soEvenFourRho r).1 + 8 := by
                        rw [AddSubgroup.coe_add, soEvenInner4_add_left,
                          soEvenInner4_comm (soEvenSimpleRoot r i).1,
                          soEvenInner4_simpleRoot hr, soEvenCartanPair_fourRho hr]; ring
                      have hleup := hmax _ hup
                      have hd8 : 8 ≤ d := by omega
                      rw [ihd (d - 8) (by omega) _ hup (by omega)]
                      rfl
                    · rw [wtProj_zero _ hup, LinearMap.comp_zero]; rfl
          · rw [← hy_wt, wtProj_zero _ hmem]; rfl
      have h1 : wordEval opF f = wordEval opF f ∘ₗ ∑ w ∈ wtSupp, wtProj w := by
        rw [sum_wtProj, LinearMap.comp_id]
      rw [h1, linearMap_comp_sum]
      refine Finset.sum_eq_zero fun w hwmem ↦ ?_
      have hle := hmax w hwmem
      exact hdepth (soEvenInner4 hw.1 (soEvenFourRho r).1 -
        soEvenInner4 w.1 (soEvenFourRho r).1).toNat w hwmem (by omega)
  exact hmain (∑ i : Fin r, ν i) ν rfl f hf

end CategoryTheory
