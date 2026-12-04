module

public import PaperLib.Geometry.CRHypersurface.LeviForm

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Model Heisenberg Pseudospheres and Local Pseudosphericity

Layer 3 theory of the model Heisenberg $(k, n-k)$-pseudospheres
$\mathbb{H}_{n, k} \subseteq \mathbb{C}^n \times \mathbb{C}$ and the model Heisenberg sphere
$\mathbb{S}_{\mathrm{H}}^3 \subseteq \mathbb{C}^2$, their complexified graphing functions, the
signature-flip involution, local $(k, n-k)$-pseudosphericity and sphericity, and geometric
regularity of $\mathbb{H}_{n, k}$ (smooth CR hypersurface structure, connectedness, Heisenberg left
translations, everywhere CR Levi nondegeneracy, and automatic CR Levi nondegeneracy of every
pseudospherical point).

## Main declarations

- `TauCeti.heisenbergSign`, `TauCeti.heisenbergBilinearForm`, `TauCeti.heisenbergGraphingFun`,
  `TauCeti.heisenbergGraphingFunTBar`, `TauCeti.heisenbergPseudosphere`,
  `TauCeti.heisenbergSphereGraphingFunC2`, `TauCeti.heisenbergSphereC2`.
- `TauCeti.heisenbergSignatureFlipEquiv`, `TauCeti.IsPseudoSphericalAt`,
  `TauCeti.IsSomePseudoSphericalAt`, `TauCeti.isSomePseudoSphericalAt_iff_exists_le`,
  `TauCeti.IsSphericalAt`, `TauCeti.isSomePseudoSphericalAt_one_iff_isSphericalAt`.
- `TauCeti.isRealAnalyticCRHypersurface_heisenbergPseudosphere`,
  `TauCeti.isConnected_heisenbergPseudosphere`, `TauCeti.heisenbergTranslationBiholomorphism`,
  `TauCeti.isCRLeviNondegenerateAt_heisenbergPseudosphere`,
  `TauCeti.crLeviDegenerateLocus_heisenbergPseudosphere`,
  `TauCeti.IsPseudoSphericalAt.isCRLeviNondegenerateAt`,
  `TauCeti.IsSomePseudoSphericalAt.isCRLeviNondegenerateAt`.
-/

@[expose] public section

open Complex ComplexConjugate Filter Function Metric Set Topology
open scoped ContDiff

namespace TauCeti

open PaperLib

/-! ### Part 1: Heisenberg Signatures, Complexified Graphing Functions, and Model Quadrics -/

section HeisenbergModels

/-- For an index $j \in \mathrm{Fin}\, n$ and signature parameter $k \in \mathbb{N}$,
`heisenbergSign k j` is $-1 \in \mathbb{C}$ when $j < k$ and $+1 \in \mathbb{C}$ when $j \ge k$. -/
def heisenbergSign {n : ℕ} (k : ℕ) (j : Fin n) : ℂ :=
  if (j : ℕ) < k then -1 else 1

@[simp]
theorem heisenbergSign_of_lt {n k : ℕ} {j : Fin n} (h : (j : ℕ) < k) :
    heisenbergSign k j = -1 := by simp [heisenbergSign, h]

@[simp]
theorem heisenbergSign_of_le {n k : ℕ} {j : Fin n} (h : k ≤ (j : ℕ)) :
    heisenbergSign k j = 1 := by simp [heisenbergSign, not_lt.mpr h]

lemma heisenbergSign_zero {n : ℕ} (j : Fin n) : heisenbergSign 0 j = 1 :=
  heisenbergSign_of_le (Nat.zero_le _)

/-- Reversing the index and replacing $k$ by $n - k$ (for $k \le n$) negates `heisenbergSign`. -/
theorem heisenbergSign_rev {n k : ℕ} (hk : k ≤ n) (j : Fin n) :
    heisenbergSign (n - k) (Fin.rev j) = -heisenbergSign k j := by
  have hj : (j : ℕ) < n := j.isLt
  have hrev : (Fin.rev j : ℕ) = n - ((j : ℕ) + 1) := Fin.val_rev j
  by_cases h : (j : ℕ) < k
  · rw [heisenbergSign_of_lt h, heisenbergSign_of_le (by omega)]; norm_num
  · rw [heisenbergSign_of_le (not_lt.mp h), heisenbergSign_of_lt (by omega)]

@[simp]
theorem heisenbergSign_mul_self {n : ℕ} (k : ℕ) (j : Fin n) :
    heisenbergSign k j * heisenbergSign k j = 1 := by
  unfold heisenbergSign; split_ifs <;> ring

@[simp]
theorem heisenbergSign_ne_zero {n : ℕ} (k : ℕ) (j : Fin n) :
    heisenbergSign k j ≠ 0 := by
  unfold heisenbergSign; split_ifs <;> norm_num

@[simp]
theorem heisenbergSign_inv {n : ℕ} (k : ℕ) (j : Fin n) :
    (heisenbergSign k j)⁻¹ = heisenbergSign k j := by
  unfold heisenbergSign; split_ifs <;> norm_num

@[simp]
theorem star_heisenbergSign {n : ℕ} (k : ℕ) (j : Fin n) :
    star (heisenbergSign k j) = heisenbergSign k j := by
  unfold heisenbergSign; split_ifs <;> simp

lemma two_mul_I_mul_heisenbergSign_ne_zero {n : ℕ} (k : ℕ) (j : Fin n) :
    2 * Complex.I * heisenbergSign k j ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (heisenbergSign_ne_zero k j)

/-- The signature $(k, n-k)$ bilinear form $\sum_{j=0}^{n-1} \epsilon_j z_j \underline{z}_j$. -/
def heisenbergBilinearForm (n k : ℕ) (z uz : Fin n → ℂ) : ℂ :=
  ∑ j : Fin n, heisenbergSign k j * z j * uz j

lemma heisenbergBilinearForm_def (n k : ℕ) (z uz : Fin n → ℂ) :
    heisenbergBilinearForm n k z uz = ∑ j : Fin n, heisenbergSign k j * z j * uz j := rfl

@[simp]
theorem heisenbergBilinearForm_zero_left (n k : ℕ) (uz : Fin n → ℂ) :
    heisenbergBilinearForm n k 0 uz = 0 := by simp [heisenbergBilinearForm]

@[simp]
theorem heisenbergBilinearForm_zero_right (n k : ℕ) (z : Fin n → ℂ) :
    heisenbergBilinearForm n k z 0 = 0 := by simp [heisenbergBilinearForm]

/-- The complexified graphing function
$\Theta(z, \underline{z}, \underline{w}) = \underline{w} + 2i \sum_{j=0}^{n-1} \epsilon_j z_j
\underline{z}_j$ of the Heisenberg $(k, n-k)$-pseudosphere. -/
def heisenbergGraphingFun (n k : ℕ) (p : (Fin n → ℂ) × (Fin n → ℂ) × ℂ) : ℂ :=
  p.2.2 + 2 * Complex.I * heisenbergBilinearForm n k p.1 p.2.1

lemma heisenbergGraphingFun_def (n k : ℕ) (p : (Fin n → ℂ) × (Fin n → ℂ) × ℂ) :
    heisenbergGraphingFun n k p =
      p.2.2 + 2 * Complex.I * ∑ j : Fin n, heisenbergSign k j * p.1 j * p.2.1 j := rfl

@[simp]
theorem heisenbergGraphingFun_zero (n k : ℕ) :
    heisenbergGraphingFun n k 0 = 0 := by simp [heisenbergGraphingFun]

/-- `heisenbergGraphingFun n k` is complex-analytic at every point. -/
@[fun_prop]
theorem analyticAt_heisenbergGraphingFun (n k : ℕ) (p : (Fin n → ℂ) × (Fin n → ℂ) × ℂ) :
    AnalyticAt ℂ (heisenbergGraphingFun n k) p := by
  unfold heisenbergGraphingFun heisenbergBilinearForm
  refine (analyticAt_snd.comp analyticAt_snd).add (analyticAt_const.mul ?_)
  refine Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ ?_
  have h1 : AnalyticAt ℂ (fun q : (Fin n → ℂ) × (Fin n → ℂ) × ℂ ↦ q.1 j) p :=
    ((ContinuousLinearMap.proj (R := ℂ) j).analyticAt p.1).comp_of_eq analyticAt_fst rfl
  have h21 : AnalyticAt ℂ (fun q : (Fin n → ℂ) × (Fin n → ℂ) × ℂ ↦ q.2.1) p :=
    analyticAt_fst.comp analyticAt_snd
  have h2 : AnalyticAt ℂ (fun q : (Fin n → ℂ) × (Fin n → ℂ) × ℂ ↦ q.2.1 j) p :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).analyticAt p.2.1).comp_of_eq
      h21 rfl
  exact (analyticAt_const.mul h1).mul h2

/-- `heisenbergGraphingFun n k` is complex-analytic on a neighborhood of any subset $U$. -/
@[fun_prop]
theorem analyticOnNhd_heisenbergGraphingFun (n k : ℕ)
    (U : Set ((Fin n → ℂ) × (Fin n → ℂ) × ℂ)) :
    AnalyticOnNhd ℂ (heisenbergGraphingFun n k) U :=
  fun p _ ↦ analyticAt_heisenbergGraphingFun n k p

/-- The complexified graphing function of the Heisenberg $(k, n-k)$-pseudosphere in bundled
coordinates $(z, \underline{t}) \in (\mathrm{Fin}\, n \to \mathbb{C}) \times
(\mathrm{Fin}\, (n + 1) \to \mathbb{C})$. -/
def heisenbergGraphingFunTBar (n k : ℕ) (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) : ℂ :=
  x.2 (Fin.last n) +
    2 * Complex.I * ∑ j : Fin n, heisenbergSign k j * x.1 j * x.2 (Fin.castSucc j)

lemma heisenbergGraphingFunTBar_def (n k : ℕ) (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    heisenbergGraphingFunTBar n k x =
      x.2 (Fin.last n) +
        2 * Complex.I * ∑ j : Fin n, heisenbergSign k j * x.1 j * x.2 (Fin.castSucc j) := rfl

lemma heisenbergGraphingFunTBar_eq_heisenbergGraphingFun (n k : ℕ)
    (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    heisenbergGraphingFunTBar n k x =
      heisenbergGraphingFun n k (x.1, fun j ↦ x.2 (Fin.castSucc j), x.2 (Fin.last n)) := rfl

@[simp]
theorem heisenbergGraphingFunTBar_zero (n k : ℕ) :
    heisenbergGraphingFunTBar n k 0 = 0 := by simp [heisenbergGraphingFunTBar]

/-- `heisenbergGraphingFunTBar n k` is complex-analytic at every point. -/
@[fun_prop]
theorem analyticAt_heisenbergGraphingFunTBar (n k : ℕ) (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    AnalyticAt ℂ (heisenbergGraphingFunTBar n k) x := by
  unfold heisenbergGraphingFunTBar
  have hlast : AnalyticAt ℂ (fun q : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ q.2 (Fin.last n)) x :=
    ((ContinuousLinearMap.proj (R := ℂ) (Fin.last n)).analyticAt x.2).comp_of_eq analyticAt_snd rfl
  refine hlast.add (analyticAt_const.mul ?_)
  refine Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ ?_
  have h1 : AnalyticAt ℂ (fun q : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ q.1 j) x :=
    ((ContinuousLinearMap.proj (R := ℂ) j).analyticAt x.1).comp_of_eq analyticAt_fst rfl
  have h2 : AnalyticAt ℂ (fun q : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ q.2 (Fin.castSucc j)) x :=
    ((ContinuousLinearMap.proj (R := ℂ) (Fin.castSucc j)).analyticAt x.2).comp_of_eq
      analyticAt_snd rfl
  exact (analyticAt_const.mul h1).mul h2

/-- `heisenbergGraphingFunTBar n k` is complex-analytic on a neighborhood of any subset $U$. -/
@[fun_prop]
theorem analyticOnNhd_heisenbergGraphingFunTBar (n k : ℕ)
    (U : Set ((Fin n → ℂ) × (Fin (n + 1) → ℂ))) :
    AnalyticOnNhd ℂ (heisenbergGraphingFunTBar n k) U :=
  fun x _ ↦ analyticAt_heisenbergGraphingFunTBar n k x

/-- The model Heisenberg $(k, n-k)$-pseudosphere in
$(\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$, defined by
$w = \overline{w} + 2i \sum_{j=0}^{n-1} \epsilon_j z_j \overline{z}_j$. -/
def heisenbergPseudosphere (n k : ℕ) : Set ((Fin n → ℂ) × ℂ) :=
  {p | p.2 = star p.2 + 2 * Complex.I * ∑ j : Fin n, heisenbergSign k j * p.1 j * star (p.1 j)}

@[simp]
theorem mem_heisenbergPseudosphere_iff {n k : ℕ} {p : (Fin n → ℂ) × ℂ} :
    p ∈ heisenbergPseudosphere n k ↔
      p.2 = star p.2 + 2 * Complex.I * ∑ j : Fin n, heisenbergSign k j * p.1 j * star (p.1 j) :=
  Iff.rfl

lemma mem_heisenbergPseudosphere_iff_heisenbergGraphingFun {n k : ℕ} {p : (Fin n → ℂ) × ℂ} :
    p ∈ heisenbergPseudosphere n k ↔
      p.2 = heisenbergGraphingFun n k (p.1, star p.1, star p.2) := Iff.rfl

/-- The origin belongs to `heisenbergPseudosphere n k` for all $n, k$. -/
theorem zero_mem_heisenbergPseudosphere (n k : ℕ) :
    (0 : (Fin n → ℂ) × ℂ) ∈ heisenbergPseudosphere n k := by simp [heisenbergPseudosphere]

/-- The complexified graphing function $\Theta(z, \underline{z}, \underline{w}) =
\underline{w} + 2i z \underline{z}$ of the model Heisenberg sphere in $\mathbb{C}^2$. -/
def heisenbergSphereGraphingFunC2 (x : ℂ × ℂ × ℂ) : ℂ :=
  x.2.2 + 2 * Complex.I * x.1 * x.2.1

lemma heisenbergSphereGraphingFunC2_def (x : ℂ × ℂ × ℂ) :
    heisenbergSphereGraphingFunC2 x = x.2.2 + 2 * Complex.I * x.1 * x.2.1 := rfl

@[simp]
theorem heisenbergSphereGraphingFunC2_zero :
    heisenbergSphereGraphingFunC2 0 = 0 := by simp [heisenbergSphereGraphingFunC2]

lemma heisenbergGraphingFun_one_zero (p : (Fin 1 → ℂ) × (Fin 1 → ℂ) × ℂ) :
    heisenbergGraphingFun 1 0 p = heisenbergSphereGraphingFunC2 (p.1 0, p.2.1 0, p.2.2) := by
  simp [heisenbergGraphingFun, heisenbergBilinearForm, heisenbergSphereGraphingFunC2, mul_assoc]

/-- `heisenbergSphereGraphingFunC2` is complex-analytic at every point of $\mathbb{C}^3$. -/
@[fun_prop]
theorem analyticAt_heisenbergSphereGraphingFunC2 (x : ℂ × ℂ × ℂ) :
    AnalyticAt ℂ heisenbergSphereGraphingFunC2 x := by
  unfold heisenbergSphereGraphingFunC2
  exact (analyticAt_snd.comp analyticAt_snd).add
    ((analyticAt_const.mul analyticAt_fst).mul (analyticAt_fst.comp analyticAt_snd))

/-- `heisenbergSphereGraphingFunC2` is complex-analytic on a neighborhood of any subset $U$. -/
@[fun_prop]
theorem analyticOnNhd_heisenbergSphereGraphingFunC2 (U : Set (ℂ × ℂ × ℂ)) :
    AnalyticOnNhd ℂ heisenbergSphereGraphingFunC2 U :=
  fun x _ ↦ analyticAt_heisenbergSphereGraphingFunC2 x

/-- The model Heisenberg sphere in $\mathbb{C}^2$, defined by
$w = \overline{w} + 2i z \overline{z}$. -/
def heisenbergSphereC2 : Set (ℂ × ℂ) :=
  {p | p.2 = star p.2 + 2 * Complex.I * p.1 * star p.1}

@[simp]
theorem mem_heisenbergSphereC2_iff {p : ℂ × ℂ} :
    p ∈ heisenbergSphereC2 ↔ p.2 = star p.2 + 2 * Complex.I * p.1 * star p.1 := Iff.rfl

lemma mem_heisenbergSphereC2_iff_heisenbergSphereGraphingFunC2 {p : ℂ × ℂ} :
    p ∈ heisenbergSphereC2 ↔
      p.2 = heisenbergSphereGraphingFunC2 (p.1, star p.1, star p.2) := Iff.rfl

/-- The origin belongs to `heisenbergSphereC2`. -/
theorem zero_mem_heisenbergSphereC2 : (0 : ℂ × ℂ) ∈ heisenbergSphereC2 := by
  simp [heisenbergSphereC2]

lemma equivFinOneCn1_mem_heisenbergSphereC2_iff {p : (Fin 1 → ℂ) × ℂ} :
    equivFinOneCn1 p ∈ heisenbergSphereC2 ↔ p ∈ heisenbergPseudosphere 1 0 := by
  simp [heisenbergSphereC2, heisenbergPseudosphere, mul_assoc]

/-- `equivFinOneCn1` maps `heisenbergPseudosphere 1 0` bijectively onto `heisenbergSphereC2`. -/
theorem equivFinOneCn1_image_heisenbergPseudosphere :
    equivFinOneCn1 '' heisenbergPseudosphere 1 0 = heisenbergSphereC2 := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact equivFinOneCn1_mem_heisenbergSphereC2_iff.mpr hp
  · intro hq
    exact ⟨equivFinOneCn1.symm q,
      equivFinOneCn1_mem_heisenbergSphereC2_iff.mp (by simpa using hq),
      equivFinOneCn1.apply_symm_apply q⟩

end HeisenbergModels

/-! ### Part 2: Signature-Flip Involution, Pseudosphericity, and Sphericity -/

section PseudoSphericity

/-- Global $\mathbb{C}$-linear involution $(z, w) \mapsto (z \circ \mathrm{rev}, -w)$ on
$(\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$, mapping `heisenbergPseudosphere n k` onto
`heisenbergPseudosphere n (n - k)` for every $k \le n$. -/
def heisenbergSignatureFlipEquiv (n : ℕ) :
    ((Fin n → ℂ) × ℂ) ≃L[ℂ] ((Fin n → ℂ) × ℂ) where
  toFun p := (fun j ↦ p.1 (Fin.rev j), -p.2)
  invFun p := (fun j ↦ p.1 (Fin.rev j), -p.2)
  map_add' p q := Prod.ext rfl (neg_add p.2 q.2)
  map_smul' c p := Prod.ext rfl (smul_neg c p.2).symm
  left_inv p := Prod.ext (funext fun j ↦ by simp) (neg_neg p.2)
  right_inv p := Prod.ext (funext fun j ↦ by simp) (neg_neg p.2)
  continuous_toFun :=
    (continuous_pi fun j ↦ (continuous_apply (Fin.rev j)).comp continuous_fst).prodMk
      continuous_snd.neg
  continuous_invFun :=
    (continuous_pi fun j ↦ (continuous_apply (Fin.rev j)).comp continuous_fst).prodMk
      continuous_snd.neg

@[simp]
theorem heisenbergSignatureFlipEquiv_apply (n : ℕ) (p : (Fin n → ℂ) × ℂ) :
    heisenbergSignatureFlipEquiv n p = (fun j ↦ p.1 (Fin.rev j), -p.2) := rfl

@[simp]
theorem heisenbergSignatureFlipEquiv_symm (n : ℕ) :
    (heisenbergSignatureFlipEquiv n).symm = heisenbergSignatureFlipEquiv n := rfl

/-- For $k \le n$, `heisenbergSignatureFlipEquiv n` maps `heisenbergPseudosphere n k` bijectively
onto `heisenbergPseudosphere n (n - k)`. -/
theorem heisenbergSignatureFlipEquiv_mem_iff {n k : ℕ} (hk : k ≤ n) (p : (Fin n → ℂ) × ℂ) :
    heisenbergSignatureFlipEquiv n p ∈ heisenbergPseudosphere n (n - k) ↔
      p ∈ heisenbergPseudosphere n k := by
  simp only [mem_heisenbergPseudosphere_iff, heisenbergSignatureFlipEquiv_apply, star_neg]
  have hsum :
      (∑ j : Fin n, heisenbergSign (n - k) j * p.1 (Fin.rev j) * star (p.1 (Fin.rev j))) =
        -(∑ j : Fin n, heisenbergSign k j * p.1 j * star (p.1 j)) := by
    rw [← Finset.sum_neg_distrib]
    refine (Equiv.sum_comp Fin.revPerm
      (fun j ↦ heisenbergSign (n - k) j * p.1 (Fin.rev j) * star (p.1 (Fin.rev j)))).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Fin.revPerm, heisenbergSign_rev hk j]
  rw [hsum, mul_neg, ← neg_add, neg_inj]

/-- For $k \le n$, the model Heisenberg $(k, n-k)$- and $(n-k, k)$-pseudospheres are locally
biholomorphic at $0$ via `heisenbergSignatureFlipEquiv n`. -/
theorem isLocallyBiholomorphicAt_heisenbergPseudosphere_sub {n k : ℕ} (hk : k ≤ n) :
    IsLocallyBiholomorphicAt (heisenbergPseudosphere n k) (heisenbergPseudosphere n (n - k)) 0 0 :=
  ⟨LocalBiholomorphismAt.ofContinuousLinearEquiv (heisenbergSignatureFlipEquiv n)
    (fun x ↦ (heisenbergSignatureFlipEquiv_mem_iff hk x).symm) (map_zero _)⟩

/-- A hypersurface $M \subseteq (\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$ is
*$(k, n-k)$-pseudospherical at $p$* if $p \in M$ and $(M, p)$ is locally biholomorphic to
`heisenbergPseudosphere n k` at $0$. -/
def IsPseudoSphericalAt (n k : ℕ) (M : Set ((Fin n → ℂ) × ℂ)) (p : (Fin n → ℂ) × ℂ) : Prop :=
  p ∈ M ∧ IsLocallyBiholomorphicAt M (heisenbergPseudosphere n k) p 0

@[simp]
theorem isPseudoSphericalAt_iff {n k : ℕ} {M : Set ((Fin n → ℂ) × ℂ)} {p : (Fin n → ℂ) × ℂ} :
    IsPseudoSphericalAt n k M p ↔
      p ∈ M ∧ IsLocallyBiholomorphicAt M (heisenbergPseudosphere n k) p 0 := Iff.rfl

lemma IsPseudoSphericalAt.mem {n k : ℕ} {M : Set ((Fin n → ℂ) × ℂ)} {p : (Fin n → ℂ) × ℂ}
    (h : IsPseudoSphericalAt n k M p) : p ∈ M := h.1

lemma IsPseudoSphericalAt.of_isLocallyBiholomorphicAt {n k : ℕ}
    {M M' : Set ((Fin n → ℂ) × ℂ)} {p p' : (Fin n → ℂ) × ℂ}
    (h : IsLocallyBiholomorphicAt M M' p p') (hM' : IsPseudoSphericalAt n k M' p') :
    IsPseudoSphericalAt n k M p :=
  ⟨h.mem_iff.mpr hM'.1, h.trans hM'.2⟩

lemma isPseudoSphericalAt_inter_open_iff {n k : ℕ} {M U : Set ((Fin n → ℂ) × ℂ)}
    {p : (Fin n → ℂ) × ℂ} (hU : IsOpen U) (hpU : p ∈ U) :
    IsPseudoSphericalAt n k (M ∩ U) p ↔ IsPseudoSphericalAt n k M p := by
  simp only [isPseudoSphericalAt_iff, mem_inter_iff, hpU, and_true,
    isLocallyBiholomorphicAt_inter_open_left_iff hU hpU]

/-- For $k \le n$, $(k, n-k)$-pseudosphericity implies $(n-k, k)$-pseudosphericity via
`heisenbergSignatureFlipEquiv n`. -/
theorem IsPseudoSphericalAt.symm_signature {n k : ℕ} {M : Set ((Fin n → ℂ) × ℂ)}
    {p : (Fin n → ℂ) × ℂ} (hk : k ≤ n) (h : IsPseudoSphericalAt n k M p) :
    IsPseudoSphericalAt n (n - k) M p :=
  ⟨h.1, h.2.trans (isLocallyBiholomorphicAt_heisenbergPseudosphere_sub hk)⟩

/-- A hypersurface $M \subseteq (\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$ is
*pseudospherical at $p$* if there exists $l$ with $0 \le l \le n - l$ such that $M$ is
$(l, n-l)$-pseudospherical at $p$. -/
def IsSomePseudoSphericalAt (n : ℕ) (M : Set ((Fin n → ℂ) × ℂ)) (p : (Fin n → ℂ) × ℂ) : Prop :=
  ∃ l, l ≤ n - l ∧ IsPseudoSphericalAt n l M p

@[simp]
theorem isSomePseudoSphericalAt_iff {n : ℕ} {M : Set ((Fin n → ℂ) × ℂ)} {p : (Fin n → ℂ) × ℂ} :
    IsSomePseudoSphericalAt n M p ↔ ∃ l, l ≤ n - l ∧ IsPseudoSphericalAt n l M p := Iff.rfl

lemma IsSomePseudoSphericalAt.mem {n : ℕ} {M : Set ((Fin n → ℂ) × ℂ)} {p : (Fin n → ℂ) × ℂ}
    (h : IsSomePseudoSphericalAt n M p) : p ∈ M :=
  let ⟨_, _, hps⟩ := h; hps.mem

/-- Normalized pseudosphericity ($0 \le l \le n - l$) is equivalent to unrestricted
$(l, n-l)$-pseudosphericity for some $l \le n$, via `heisenbergSignatureFlipEquiv n`. -/
theorem isSomePseudoSphericalAt_iff_exists_le {n : ℕ} {M : Set ((Fin n → ℂ) × ℂ)}
    {p : (Fin n → ℂ) × ℂ} :
    IsSomePseudoSphericalAt n M p ↔ ∃ l ≤ n, IsPseudoSphericalAt n l M p := by
  constructor
  · rintro ⟨l, hl, hps⟩; exact ⟨l, by omega, hps⟩
  · rintro ⟨l, hl, hps⟩
    by_cases h : l ≤ n - l
    · exact ⟨l, h, hps⟩
    · exact ⟨n - l, by omega, hps.symm_signature hl⟩

lemma IsPseudoSphericalAt.isSomePseudoSphericalAt {n k : ℕ} {M : Set ((Fin n → ℂ) × ℂ)}
    {p : (Fin n → ℂ) × ℂ} (hk : k ≤ n) (h : IsPseudoSphericalAt n k M p) :
    IsSomePseudoSphericalAt n M p :=
  isSomePseudoSphericalAt_iff_exists_le.mpr ⟨k, hk, h⟩

lemma IsSomePseudoSphericalAt.of_isLocallyBiholomorphicAt {n : ℕ}
    {M M' : Set ((Fin n → ℂ) × ℂ)} {p p' : (Fin n → ℂ) × ℂ}
    (h : IsLocallyBiholomorphicAt M M' p p') (hM' : IsSomePseudoSphericalAt n M' p') :
    IsSomePseudoSphericalAt n M p :=
  let ⟨l, hl, hps⟩ := hM'; ⟨l, hl, hps.of_isLocallyBiholomorphicAt h⟩

lemma isSomePseudoSphericalAt_inter_open_iff {n : ℕ} {M U : Set ((Fin n → ℂ) × ℂ)}
    {p : (Fin n → ℂ) × ℂ} (hU : IsOpen U) (hpU : p ∈ U) :
    IsSomePseudoSphericalAt n (M ∩ U) p ↔ IsSomePseudoSphericalAt n M p := by
  simp only [isSomePseudoSphericalAt_iff, isPseudoSphericalAt_inter_open_iff hU hpU]

lemma isSomePseudoSphericalAt_affine_image_iff {n : ℕ}
    (L : ((Fin n → ℂ) × ℂ) ≃L[ℂ] ((Fin n → ℂ) × ℂ)) (a : (Fin n → ℂ) × ℂ)
    {M : Set ((Fin n → ℂ) × ℂ)} {p : (Fin n → ℂ) × ℂ} :
    IsSomePseudoSphericalAt n ((fun x ↦ L (x - a)) '' M) (L (p - a)) ↔
      IsSomePseudoSphericalAt n M p := by
  let φ : ((Fin n → ℂ) × ℂ) ≃ₜ ((Fin n → ℂ) × ℂ) :=
    (Homeomorph.subRight a).trans L.toHomeomorph
  have hmem : ∀ x, x ∈ M ↔ L (x - a) ∈ (fun y ↦ L (y - a)) '' M := fun x ↦
    (φ.injective.mem_set_image (a := x) (s := M)).symm
  have hb : IsLocallyBiholomorphicAt M ((fun y ↦ L (y - a)) '' M) p (L (p - a)) :=
    ⟨localBiholomorphismAtAffine L a hmem p⟩
  exact ⟨fun h ↦ h.of_isLocallyBiholomorphicAt hb,
    fun h ↦ h.of_isLocallyBiholomorphicAt hb.symm⟩

/-- A hypersurface $M \subseteq \mathbb{C}^2$ is *spherical at $p$* if $p \in M$ and $(M, p)$ is
locally biholomorphic to `heisenbergSphereC2` at $0$. -/
def IsSphericalAt (M : Set (ℂ × ℂ)) (p : ℂ × ℂ) : Prop :=
  p ∈ M ∧ IsLocallyBiholomorphicAt M heisenbergSphereC2 p 0

@[simp]
theorem isSphericalAt_iff {M : Set (ℂ × ℂ)} {p : ℂ × ℂ} :
    IsSphericalAt M p ↔ p ∈ M ∧ IsLocallyBiholomorphicAt M heisenbergSphereC2 p 0 := Iff.rfl

lemma IsSphericalAt.mem {M : Set (ℂ × ℂ)} {p : ℂ × ℂ} (h : IsSphericalAt M p) : p ∈ M := h.1

lemma IsSphericalAt.of_isLocallyBiholomorphicAt {M M' : Set (ℂ × ℂ)} {p p' : ℂ × ℂ}
    (h : IsLocallyBiholomorphicAt M M' p p') (hM' : IsSphericalAt M' p') :
    IsSphericalAt M p :=
  ⟨h.mem_iff.mpr hM'.1, h.trans hM'.2⟩

lemma isSphericalAt_inter_open_iff {M U : Set (ℂ × ℂ)} {p : ℂ × ℂ}
    (hU : IsOpen U) (hpU : p ∈ U) :
    IsSphericalAt (M ∩ U) p ↔ IsSphericalAt M p := by
  simp only [isSphericalAt_iff, mem_inter_iff, hpU, and_true,
    isLocallyBiholomorphicAt_inter_open_left_iff hU hpU]

lemma isSphericalAt_affine_image_iff (L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ)) (a : ℂ × ℂ)
    {M : Set (ℂ × ℂ)} {p : ℂ × ℂ} :
    IsSphericalAt ((fun x ↦ L (x - a)) '' M) (L (p - a)) ↔ IsSphericalAt M p := by
  let φ : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) := (Homeomorph.subRight a).trans L.toHomeomorph
  have hmem : ∀ x, x ∈ M ↔ L (x - a) ∈ (fun y ↦ L (y - a)) '' M := fun x ↦
    (φ.injective.mem_set_image (a := x) (s := M)).symm
  have hb : IsLocallyBiholomorphicAt M ((fun y ↦ L (y - a)) '' M) p (L (p - a)) :=
    ⟨localBiholomorphismAtAffine L a hmem p⟩
  exact ⟨fun h ↦ h.of_isLocallyBiholomorphicAt hb, fun h ↦ h.of_isLocallyBiholomorphicAt hb.symm⟩

/-- Equivalence between `IsSomePseudoSphericalAt 1` on $(\mathrm{Fin}\, 1 \to \mathbb{C}) \times
\mathbb{C}$ and `IsSphericalAt` on $\mathbb{C} \times \mathbb{C}$ via `equivFinOneCn1`. -/
theorem isSomePseudoSphericalAt_one_iff_isSphericalAt {M : Set ((Fin 1 → ℂ) × ℂ)}
    {p : (Fin 1 → ℂ) × ℂ} :
    IsSomePseudoSphericalAt 1 M p ↔
      IsSphericalAt (equivFinOneCn1 '' M) (equivFinOneCn1 p) := by
  have hp0 : IsSomePseudoSphericalAt 1 M p ↔ IsPseudoSphericalAt 1 0 M p := by
    constructor
    · rintro ⟨l, hl, hps⟩
      obtain rfl : l = 0 := by omega
      exact hps
    · exact fun h ↦ ⟨0, Nat.zero_le _, h⟩
  rw [hp0, isPseudoSphericalAt_iff, isSphericalAt_iff,
    equivFinOneCn1.injective.mem_set_image]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨Φ⟩
    have h1 := Φ.mapContinuousLinearEquiv equivFinOneCn1
    rw [equivFinOneCn1_image_heisenbergPseudosphere, map_zero] at h1
    exact ⟨h1⟩
  · rintro ⟨Ψ⟩
    have h1 := Ψ.mapContinuousLinearEquiv equivFinOneCn1.symm
    have hM_eq : equivFinOneCn1.symm '' (equivFinOneCn1 '' M) = M := by
      ext x; simp
    have hH_eq : equivFinOneCn1.symm '' heisenbergSphereC2 = heisenbergPseudosphere 1 0 := by
      rw [← equivFinOneCn1_image_heisenbergPseudosphere]
      ext x; simp
    rw [hM_eq, hH_eq, equivFinOneCn1.symm_apply_apply, map_zero] at h1
    exact ⟨h1⟩

/-- `heisenbergPseudosphere n k` is $(k, n-k)$-pseudospherical at $0$. -/
theorem isPseudoSphericalAt_heisenbergPseudosphere_zero (n k : ℕ) :
    IsPseudoSphericalAt n k (heisenbergPseudosphere n k) 0 :=
  ⟨zero_mem_heisenbergPseudosphere n k, IsLocallyBiholomorphicAt.refl _ 0⟩

/-- For $k \le n$, `heisenbergPseudosphere n k` is locally pseudospherical at $0$. -/
theorem isSomePseudoSphericalAt_heisenbergPseudosphere_zero {n k : ℕ} (hk : k ≤ n) :
    IsSomePseudoSphericalAt n (heisenbergPseudosphere n k) 0 :=
  (isPseudoSphericalAt_heisenbergPseudosphere_zero n k).isSomePseudoSphericalAt hk

/-- `heisenbergSphereC2` is locally spherical at $0$. -/
theorem isSphericalAt_heisenbergSphereC2_zero : IsSphericalAt heisenbergSphereC2 0 :=
  ⟨zero_mem_heisenbergSphereC2, IsLocallyBiholomorphicAt.refl _ 0⟩

end PseudoSphericity

/-! ### Part 3: Smoothness, Connectedness, and CR Levi Nondegeneracy of Heisenberg Pseudospheres -/

section HeisenbergRegularityAndLevi

private def heisenbergSignReal {n : ℕ} (k : ℕ) (j : Fin n) : ℝ :=
  if (j : ℕ) < k then -1 else 1

private lemma ofReal_heisenbergSignReal {n : ℕ} (k : ℕ) (j : Fin n) :
    (heisenbergSignReal k j : ℂ) = heisenbergSign k j := by
  unfold heisenbergSignReal heisenbergSign; split_ifs <;> simp

private lemma heisenbergSignReal_sq {n : ℕ} (k : ℕ) (j : Fin n) :
    heisenbergSignReal k j ^ 2 = 1 := by
  unfold heisenbergSignReal; split_ifs <;> norm_num

private def heisenbergQuadSum (n k : ℕ) (z : Fin n → ℂ) : ℝ :=
  ∑ j : Fin n, heisenbergSignReal k j * ((z j).re ^ 2 + (z j).im ^ 2)

private def heisenbergDefiningFun (n k : ℕ) (p : (Fin n → ℂ) × ℂ) : ℝ :=
  p.2.im - heisenbergQuadSum n k p.1

private lemma mem_heisenbergPseudosphere_iff_definingFun {n k : ℕ} {p : (Fin n → ℂ) × ℂ} :
    p ∈ heisenbergPseudosphere n k ↔ heisenbergDefiningFun n k p = 0 := by
  rw [mem_heisenbergPseudosphere_iff, heisenbergDefiningFun, sub_eq_zero]
  have hsum : (∑ j : Fin n, heisenbergSign k j * p.1 j * star (p.1 j)) =
      (heisenbergQuadSum n k p.1 : ℂ) := by
    unfold heisenbergQuadSum
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← ofReal_heisenbergSignReal, mul_assoc, Complex.star_def, Complex.mul_conj,
      Complex.normSq_apply]
    push_cast; ring
  rw [hsum]
  constructor
  · intro h
    have him := congr_arg Complex.im h
    simp only [Complex.star_def, add_im, conj_im, mul_im, mul_re, re_ofNat, im_ofNat,
      ofReal_re, ofReal_im, I_re, I_im] at him
    linarith
  · intro him
    apply Complex.ext
    · simp
    · simp only [Complex.star_def, add_im, conj_im, mul_im, mul_re, re_ofNat, im_ofNat,
        ofReal_re, ofReal_im, I_re, I_im]
      linarith

private lemma analyticAt_heisenbergQuadSum (n k : ℕ) (z : Fin n → ℂ) :
    AnalyticAt ℝ (heisenbergQuadSum n k) z := by
  unfold heisenbergQuadSum
  refine Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ ?_
  let π : (Fin n → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj j
  have hj : AnalyticAt ℝ (fun q : Fin n → ℂ ↦ q j) z := π.analyticAt z
  have hre : AnalyticAt ℝ (fun q : Fin n → ℂ ↦ (q j).re) z :=
    (Complex.reCLM.analyticAt (z j)).comp_of_eq hj rfl
  have himj : AnalyticAt ℝ (fun q : Fin n → ℂ ↦ (q j).im) z :=
    (Complex.imCLM.analyticAt (z j)).comp_of_eq hj rfl
  exact analyticAt_const.mul ((hre.pow 2).add (himj.pow 2))

private lemma analyticAt_heisenbergDefiningFun (n k : ℕ) (p : (Fin n → ℂ) × ℂ) :
    AnalyticAt ℝ (heisenbergDefiningFun n k) p := by
  unfold heisenbergDefiningFun
  have him : AnalyticAt ℝ (fun q : (Fin n → ℂ) × ℂ ↦ q.2.im) p :=
    (Complex.imCLM.analyticAt p.2).comp_of_eq analyticAt_snd rfl
  exact him.sub ((analyticAt_heisenbergQuadSum n k p.1).comp_of_eq analyticAt_fst rfl)

private lemma hasFDerivAt_coordNormSq {n : ℕ} (j : Fin n) (x : (Fin n → ℂ) × ℂ) :
    HasFDerivAt (fun q : (Fin n → ℂ) × ℂ ↦ (q.1 j).re ^ 2 + (q.1 j).im ^ 2)
      ((2 * (x.1 j).re) • (Complex.reCLM.comp
          ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ _ _))) +
        (2 * (x.1 j).im) • (Complex.imCLM.comp
          ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ _ _)))) x := by
  let Lre : ((Fin n → ℂ) × ℂ) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ _ _))
  let Lim : ((Fin n → ℂ) × ℂ) →L[ℝ] ℝ :=
    Complex.imCLM.comp ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ _ _))
  have h1 : HasFDerivAt (fun q ↦ (Lre q) ^ 2) ((2 * Lre x) • Lre) x := by
    convert HasFDerivAt.pow (Lre.hasFDerivAt (x := x)) 2 using 1
    apply ContinuousLinearMap.ext; intro v; simp
  have h2 : HasFDerivAt (fun q ↦ (Lim q) ^ 2) ((2 * Lim x) • Lim) x := by
    convert HasFDerivAt.pow (Lim.hasFDerivAt (x := x)) 2 using 1
    apply ContinuousLinearMap.ext; intro v; simp
  exact h1.add h2

private lemma hasFDerivAt_heisenbergDefiningFun (n k : ℕ) (p : (Fin n → ℂ) × ℂ) :
    HasFDerivAt (heisenbergDefiningFun n k)
      ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ (Fin n → ℂ) ℂ)) -
        ∑ j : Fin n, heisenbergSignReal k j •
          ((2 * (p.1 j).re) • (Complex.reCLM.comp
              ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ _ _))) +
            (2 * (p.1 j).im) • (Complex.imCLM.comp
              ((ContinuousLinearMap.proj (R := ℝ) j).comp
                (ContinuousLinearMap.fst ℝ _ _))))) p := by
  have him : HasFDerivAt (fun q : (Fin n → ℂ) × ℂ ↦ q.2.im)
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ (Fin n → ℂ) ℂ)) p :=
    Complex.imCLM.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ (Fin n → ℂ) ℂ).hasFDerivAt
  have hsum : HasFDerivAt (fun q : (Fin n → ℂ) × ℂ ↦ heisenbergQuadSum n k q.1)
      (∑ j : Fin n, heisenbergSignReal k j •
        ((2 * (p.1 j).re) • (Complex.reCLM.comp
            ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ _ _))) +
          (2 * (p.1 j).im) • (Complex.imCLM.comp
            ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ _ _))))) p := by
    unfold heisenbergQuadSum
    simpa only [Finset.sum_fn] using
      HasFDerivAt.sum fun j _ ↦ (hasFDerivAt_coordNormSq j p).const_mul (heisenbergSignReal k j)
  exact him.sub hsum

private lemma fderiv_heisenbergDefiningFun_ne_zero (n k : ℕ) (p : (Fin n → ℂ) × ℂ) :
    fderiv ℝ (heisenbergDefiningFun n k) p ≠ 0 := by
  intro h0
  have hval : fderiv ℝ (heisenbergDefiningFun n k) p (0, Complex.I) = 1 := by
    rw [(hasFDerivAt_heisenbergDefiningFun n k p).fderiv]
    simp
  rw [h0] at hval
  simp at hval

/-- Every model Heisenberg $(k, n-k)$-pseudosphere is a smooth real-analytic CR hypersurface. -/
theorem isRealAnalyticCRHypersurface_heisenbergPseudosphere (n k : ℕ) :
    IsRealAnalyticCRHypersurface n (heisenbergPseudosphere n k) := by
  rw [isRealAnalyticCRHypersurface_iff_exists_definingFun]
  refine ⟨⟨0, zero_mem_heisenbergPseudosphere n k⟩, fun x _ ↦
    ⟨univ, heisenbergDefiningFun n k, isOpen_univ, trivial,
      fun y _ ↦ analyticAt_heisenbergDefiningFun n k y, ?_,
      fderiv_heisenbergDefiningFun_ne_zero n k x⟩⟩
  ext y
  simp only [mem_inter_iff, mem_univ, and_true, true_and, mem_ofPred_eq,
    mem_heisenbergPseudosphere_iff_definingFun]

/-- Every model Heisenberg $(k, n-k)$-pseudosphere is connected. -/
theorem isConnected_heisenbergPseudosphere (n k : ℕ) :
    IsConnected (heisenbergPseudosphere n k) := by
  let g : ((Fin n → ℂ) × ℝ) → ((Fin n → ℂ) × ℂ) := fun q ↦
    (q.1, (q.2 : ℂ) + (heisenbergQuadSum n k q.1 : ℂ) * Complex.I)
  have hg_cont : Continuous g := by
    refine continuous_fst.prodMk ?_
    refine (Complex.continuous_ofReal.comp continuous_snd).add ?_
    have hq_cont : Continuous (heisenbergQuadSum n k) :=
      continuous_iff_continuousAt.mpr fun z ↦ (analyticAt_heisenbergQuadSum n k z).continuousAt
    exact (Complex.continuous_ofReal.comp (hq_cont.comp continuous_fst)).mul continuous_const
  have himg : g '' univ = heisenbergPseudosphere n k := by
    ext p
    simp only [mem_image, mem_univ, true_and, mem_heisenbergPseudosphere_iff_definingFun,
      heisenbergDefiningFun, sub_eq_zero]
    constructor
    · rintro ⟨q, rfl⟩
      simp [g]
    · intro hp
      refine ⟨(p.1, p.2.re), Prod.ext rfl ?_⟩
      apply Complex.ext <;> simp [g, hp]
  rw [← himg]
  exact isConnected_univ.image g hg_cont.continuousOn

/-- Heisenberg left translation sending $0$ to $p_0 \in \mathbb{H}_{n, k}$ while preserving
$\mathbb{H}_{n, k}$ globally. -/
noncomputable def heisenbergTranslationBiholomorphism {n k : ℕ} {p₀ : (Fin n → ℂ) × ℂ}
    (hp₀ : p₀ ∈ heisenbergPseudosphere n k) :
    LocalBiholomorphismAt ((Fin n → ℂ) × ℂ)
      (heisenbergPseudosphere n k) (heisenbergPseudosphere n k) 0 p₀ := by
  let τ : ((Fin n → ℂ) × ℂ) → ((Fin n → ℂ) × ℂ) := fun p ↦
    (p.1 + p₀.1,
      p.2 + p₀.2 + 2 * Complex.I * ∑ j : Fin n, heisenbergSign k j * p.1 j * star (p₀.1 j))
  let τ_inv : ((Fin n → ℂ) × ℂ) → ((Fin n → ℂ) × ℂ) := fun q ↦
    (q.1 - p₀.1,
      q.2 - p₀.2 - 2 * Complex.I *
        ∑ j : Fin n, heisenbergSign k j * (q.1 j - p₀.1 j) * star (p₀.1 j))
  have hτ_an : ∀ x, AnalyticAt ℂ τ x := fun x ↦ by
    refine (analyticAt_fst.add analyticAt_const).prod ?_
    refine (analyticAt_snd.add analyticAt_const).add (analyticAt_const.mul ?_)
    refine Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ ?_
    let π : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
    have hj : AnalyticAt ℂ (fun q : (Fin n → ℂ) × ℂ ↦ q.1 j) x :=
      (π.analyticAt x.1).comp_of_eq analyticAt_fst rfl
    exact (analyticAt_const.mul hj).mul analyticAt_const
  have hτ_inv_an : ∀ y, AnalyticAt ℂ τ_inv y := fun y ↦ by
    refine (analyticAt_fst.sub analyticAt_const).prod ?_
    refine (analyticAt_snd.sub analyticAt_const).sub (analyticAt_const.mul ?_)
    refine Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ ?_
    let π : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
    have hj : AnalyticAt ℂ (fun q : (Fin n → ℂ) × ℂ ↦ q.1 j) y :=
      (π.analyticAt y.1).comp_of_eq analyticAt_fst rfl
    exact (analyticAt_const.mul (hj.sub analyticAt_const)).mul analyticAt_const
  let φ : ((Fin n → ℂ) × ℂ) ≃ₜ ((Fin n → ℂ) × ℂ) :=
    { toFun := τ
      invFun := τ_inv
      left_inv := fun p ↦ Prod.ext (add_sub_cancel_right _ _) (by simp [τ, τ_inv]; ring)
      right_inv := fun q ↦ Prod.ext (sub_add_cancel _ _) (by simp [τ, τ_inv]; ring)
      continuous_toFun := continuous_iff_continuousAt.mpr fun x ↦ (hτ_an x).continuousAt
      continuous_invFun := continuous_iff_continuousAt.mpr fun y ↦ (hτ_inv_an y).continuousAt }
  refine
    { toOpenPartialHomeomorph := φ.toOpenPartialHomeomorph
      mem_source := trivial
      map_pt := by simp [φ, τ]
      analyticOnNhd_toFun := fun x _ ↦ hτ_an x
      analyticOnNhd_invFun := fun y _ ↦ hτ_inv_an y
      maps_hypersurface := fun p _ ↦ ?_ }
  have hp₀_eq := mem_heisenbergPseudosphere_iff.mp hp₀
  change p ∈ heisenbergPseudosphere n k ↔ τ p ∈ heisenbergPseudosphere n k
  rw [mem_heisenbergPseudosphere_iff, mem_heisenbergPseudosphere_iff]
  dsimp only [τ]
  simp only [Pi.add_apply, star_add, star_mul', star_ofNat, star_sum, star_heisenbergSign,
    star_star]
  have hI : star (Complex.I : ℂ) = -Complex.I := Complex.conj_I
  rw [hI]
  have hexp :
      (∑ j : Fin n, heisenbergSign k j * (p.1 j + p₀.1 j) * (star (p.1 j) + star (p₀.1 j))) =
        (∑ j : Fin n, heisenbergSign k j * p.1 j * star (p.1 j)) +
        (∑ j : Fin n, heisenbergSign k j * p.1 j * star (p₀.1 j)) +
        (∑ j : Fin n, heisenbergSign k j * star (p.1 j) * p₀.1 j) +
        (∑ j : Fin n, heisenbergSign k j * p₀.1 j * star (p₀.1 j)) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp]
  constructor
  · intro hp
    linear_combination hp + hp₀_eq
  · intro hτp
    linear_combination hτp - hp₀_eq

private lemma leviForm_coordNormSq_zero {n : ℕ} (j : Fin n) (u v : (Fin n → ℂ) × ℂ) :
    leviForm (fun q : (Fin n → ℂ) × ℂ ↦ (q.1 j).re ^ 2 + (q.1 j).im ^ 2) 0 u v =
      star (u.1 j) * v.1 j := by
  let Lre : ((Fin n → ℂ) × ℂ) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ _ _))
  let Lim : ((Fin n → ℂ) × ℂ) →L[ℝ] ℝ :=
    Complex.imCLM.comp ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ _ _))
  let qf : ((Fin n → ℂ) × ℂ) → ℝ := fun q ↦ (q.1 j).re ^ 2 + (q.1 j).im ^ 2
  have hfd1 : fderiv ℝ qf =
      fun x ↦ (2 * Lre x) • Lre + (2 * Lim x) • Lim :=
    funext fun x ↦ (hasFDerivAt_coordNormSq j x).fderiv
  let B : ((Fin n → ℂ) × ℂ) →L[ℝ] ((Fin n → ℂ) × ℂ) →L[ℝ] ℝ :=
    (Lre.smulRight Lre + Lim.smulRight Lim) + (Lre.smulRight Lre + Lim.smulRight Lim)
  have hB_eval : ∀ q₁ q₂ : (Fin n → ℂ) × ℂ,
      B q₁ q₂ = 2 * ((q₁.1 j).re * (q₂.1 j).re + (q₁.1 j).im * (q₂.1 j).im) := by
    intro q₁ q₂
    change ((Lre q₁ * Lre q₂ + Lim q₁ * Lim q₂) + (Lre q₁ * Lre q₂ + Lim q₁ * Lim q₂)) = _
    change (((q₁.1 j).re * (q₂.1 j).re + (q₁.1 j).im * (q₂.1 j).im) +
      ((q₁.1 j).re * (q₂.1 j).re + (q₁.1 j).im * (q₂.1 j).im)) = _
    ring
  have hfd_eq : fderiv ℝ qf = B := by
    funext x
    apply ContinuousLinearMap.ext
    intro w
    rw [hfd1, hB_eval]
    change (2 * (x.1 j).re) * (w.1 j).re + (2 * (x.1 j).im) * (w.1 j).im = _
    ring
  have hfd2 : fderiv ℝ (fderiv ℝ qf) 0 = B := by
    rw [hfd_eq]
    exact B.fderiv
  apply Complex.ext
  · rw [re_leviForm_apply, hfd2, hB_eval, hB_eval]
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_re, mul_im, I_re, I_im,
      Complex.star_def, conj_re, conj_im]
    ring
  · rw [im_leviForm_apply, hfd2, hB_eval, hB_eval]
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_re, mul_im, I_re, I_im,
      Complex.star_def, conj_re, conj_im]
    ring

/-- Every point of `heisenbergPseudosphere n k` is CR Levi nondegenerate. -/
theorem isCRLeviNondegenerateAt_heisenbergPseudosphere (n k : ℕ)
    {p : (Fin n → ℂ) × ℂ} (hp : p ∈ heisenbergPseudosphere n k) :
    IsCRLeviNondegenerateAt (heisenbergPseudosphere n k) p := by
  rw [← (heisenbergTranslationBiholomorphism hp).isCRLeviNondegenerateAt_iff]
  have hset : heisenbergPseudosphere n k ∩ univ =
      {y ∈ univ | heisenbergDefiningFun n k y = 0} := by
    ext y
    simp only [mem_inter_iff, mem_univ, and_true, true_and, mem_ofPred_eq,
      mem_heisenbergPseudosphere_iff_definingFun]
  have h0 : heisenbergDefiningFun n k 0 = 0 :=
    mem_heisenbergPseudosphere_iff_definingFun.mp (zero_mem_heisenbergPseudosphere n k)
  have hfd0 := fderiv_heisenbergDefiningFun_ne_zero n k 0
  refine ⟨univ, heisenbergDefiningFun n k, isOpen_univ, trivial,
    fun y _ ↦ analyticAt_heisenbergDefiningFun n k y, hset, h0, hfd0, ?_⟩
  have hhd0 : fderiv ℝ (heisenbergDefiningFun n k) 0 =
      Complex.imCLM.comp (ContinuousLinearMap.snd ℝ (Fin n → ℂ) ℂ) := by
    rw [(hasFDerivAt_heisenbergDefiningFun n k 0).fderiv]
    apply ContinuousLinearMap.ext
    intro v
    simp
  have hmem_tan : ∀ v : (Fin n → ℂ) × ℂ,
      v ∈ LinearMap.ker
        (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (heisenbergDefiningFun n k) 0)).toLinearMap ↔
        v.2 = 0 := by
    intro v
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, StrongDual.extendRCLike_apply, hhd0]
    change ((v.2).im : ℂ) - Complex.I * (((Complex.I * v.2).im) : ℂ) = 0 ↔ v.2 = 0
    constructor
    · intro hv
      apply Complex.ext
      · simpa using congr_arg Complex.im hv
      · simpa using congr_arg Complex.re hv
    · intro hv; simp [hv]
  have hlevi_im : leviForm (fun q : (Fin n → ℂ) × ℂ ↦ q.2.im) 0 = 0 := by
    have heq : (fun q : (Fin n → ℂ) × ℂ ↦ q.2.im) =
        fun q ↦ ((-Complex.I) * q.2).re := by
      ext q; simp
    rw [heq]
    exact leviForm_re_eq_zero ((analyticAt_const.mul analyticAt_snd).contDiffAt (x := 0))
  have hlevi_sum : leviForm (fun q : (Fin n → ℂ) × ℂ ↦ heisenbergQuadSum n k q.1) 0 =
      ∑ j : Fin n, (heisenbergSignReal k j : ℂ) •
        leviForm (fun q : (Fin n → ℂ) × ℂ ↦ (q.1 j).re ^ 2 + (q.1 j).im ^ 2) 0 := by
    have hfn : (fun q : (Fin n → ℂ) × ℂ ↦ heisenbergQuadSum n k q.1) =
        ∑ j ∈ Finset.univ, heisenbergSignReal k j •
          (fun q : (Fin n → ℂ) × ℂ ↦ (q.1 j).re ^ 2 + (q.1 j).im ^ 2) := by
      ext q; simp [heisenbergQuadSum, smul_eq_mul]
    rw [hfn, leviForm_sum Finset.univ fun j _ ↦ ?_]
    · exact Finset.sum_congr rfl fun j _ ↦ leviForm_smul _ _ _
    · let π : (Fin n → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj j
      have hj : AnalyticAt ℝ (fun q : (Fin n → ℂ) × ℂ ↦ q.1 j) 0 :=
        (π.analyticAt ((0 : (Fin n → ℂ) × ℂ).1)).comp_of_eq analyticAt_fst rfl
      have hre : AnalyticAt ℝ (fun q : (Fin n → ℂ) × ℂ ↦ (q.1 j).re) 0 :=
        (Complex.reCLM.analyticAt 0).comp_of_eq hj rfl
      have himj : AnalyticAt ℝ (fun q : (Fin n → ℂ) × ℂ ↦ (q.1 j).im) 0 :=
        (Complex.imCLM.analyticAt 0).comp_of_eq hj rfl
      exact (analyticAt_const.mul ((hre.pow 2).add (himj.pow 2))).contDiffAt
  have hlevi_ρ : leviForm (heisenbergDefiningFun n k) 0 =
      -(∑ j : Fin n, (heisenbergSignReal k j : ℂ) •
        leviForm (fun q : (Fin n → ℂ) × ℂ ↦ (q.1 j).re ^ 2 + (q.1 j).im ^ 2) 0) := by
    have hfn : heisenbergDefiningFun n k =
        (fun q : (Fin n → ℂ) × ℂ ↦ q.2.im) +
        -(fun q : (Fin n → ℂ) × ℂ ↦ heisenbergQuadSum n k q.1) := by
      ext q; simp [heisenbergDefiningFun, sub_eq_add_neg]
    have hc1 : ContDiffAt ℝ 2 (fun q : (Fin n → ℂ) × ℂ ↦ q.2.im) 0 :=
      ((Complex.imCLM.analyticAt (0 : ℂ)).comp_of_eq analyticAt_snd rfl).contDiffAt
    have hc2 : ContDiffAt ℝ 2 (-(fun q : (Fin n → ℂ) × ℂ ↦ heisenbergQuadSum n k q.1)) 0 :=
      (((analyticAt_heisenbergQuadSum n k 0).comp_of_eq analyticAt_fst rfl).neg).contDiffAt
    rw [hfn, leviForm_add hc1 hc2, leviForm_neg, hlevi_im, zero_add, hlevi_sum]
  intro v hv hall
  have hv2 : v.2 = 0 := (hmem_tan v).mp hv
  let w : (Fin n → ℂ) × ℂ := (fun j ↦ (heisenbergSignReal k j : ℂ) * v.1 j, 0)
  have hw : w ∈ LinearMap.ker
      (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (heisenbergDefiningFun n k) 0)).toLinearMap :=
    (hmem_tan w).mpr rfl
  have h0_eval := hall w hw
  rw [hlevi_ρ] at h0_eval
  simp only [LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    leviForm_coordNormSq_zero, neg_eq_zero] at h0_eval
  have hsum_real : (∑ j : Fin n, Complex.normSq (v.1 j)) = 0 := by
    have hre := congr_arg Complex.re h0_eval
    simp only [re_sum, zero_re] at hre
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hre
    have hterm : (heisenbergSignReal k j : ℂ) * (star (w.1 j) * v.1 j) =
        (Complex.normSq (v.1 j) : ℂ) := by
      dsimp only [w]
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]
      calc
        (heisenbergSignReal k j : ℂ) * ((heisenbergSignReal k j : ℂ) * conj (v.1 j) * v.1 j)
            = ((heisenbergSignReal k j ^ 2 : ℝ) : ℂ) * (v.1 j * conj (v.1 j)) := by push_cast; ring
        _ = (Complex.normSq (v.1 j) : ℂ) := by
            rw [heisenbergSignReal_sq, Complex.mul_conj]; simp
    rw [hterm, ofReal_re]
  have hv1 : v.1 = 0 := by
    ext j
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg (v.1 i)).mp
        hsum_real j (Finset.mem_univ j))
  exact Prod.ext hv1 hv2

/-- The CR Levi degenerate locus of `heisenbergPseudosphere n k` is empty. -/
@[simp]
theorem crLeviDegenerateLocus_heisenbergPseudosphere (n k : ℕ) :
    crLeviDegenerateLocus (heisenbergPseudosphere n k) = ∅ := by
  ext p
  simp only [mem_crLeviDegenerateLocus_iff, mem_empty_iff_false, iff_false, not_and, not_not]
  exact fun hp ↦ isCRLeviNondegenerateAt_heisenbergPseudosphere n k hp

/-- Every $(k, n-k)$-pseudospherical point of any subset $M \subseteq (\mathrm{Fin}\, n \to
\mathbb{C}) \times \mathbb{C}$ is automatically CR Levi nondegenerate. -/
theorem IsPseudoSphericalAt.isCRLeviNondegenerateAt {n k : ℕ} {M : Set ((Fin n → ℂ) × ℂ)}
    {p : (Fin n → ℂ) × ℂ} (h : IsPseudoSphericalAt n k M p) :
    IsCRLeviNondegenerateAt M p :=
  h.2.isCRLeviNondegenerateAt_iff.mpr
    (isCRLeviNondegenerateAt_heisenbergPseudosphere n k (zero_mem_heisenbergPseudosphere n k))

/-- Every $(k, n-k)$-pseudospherical point of $M$ belongs to
$M \setminus \Sigma_{\mathrm{LD}}(M)$. -/
theorem IsPseudoSphericalAt.mem_diff_crLeviDegenerateLocus {n k : ℕ}
    {M : Set ((Fin n → ℂ) × ℂ)} {p : (Fin n → ℂ) × ℂ} (h : IsPseudoSphericalAt n k M p) :
    p ∈ M \ crLeviDegenerateLocus M :=
  mem_diff_crLeviDegenerateLocus_iff.mpr h.isCRLeviNondegenerateAt

/-- Every pseudospherical point of $M$ is automatically CR Levi nondegenerate. -/
theorem IsSomePseudoSphericalAt.isCRLeviNondegenerateAt {n : ℕ} {M : Set ((Fin n → ℂ) × ℂ)}
    {p : (Fin n → ℂ) × ℂ} (h : IsSomePseudoSphericalAt n M p) :
    IsCRLeviNondegenerateAt M p :=
  let ⟨_, _, hps⟩ := h; hps.isCRLeviNondegenerateAt

/-- Every pseudospherical point of $M$ belongs to $M \setminus \Sigma_{\mathrm{LD}}(M)$. -/
theorem IsSomePseudoSphericalAt.mem_diff_crLeviDegenerateLocus {n : ℕ}
    {M : Set ((Fin n → ℂ) × ℂ)} {p : (Fin n → ℂ) × ℂ} (h : IsSomePseudoSphericalAt n M p) :
    p ∈ M \ crLeviDegenerateLocus M :=
  let ⟨_, _, hps⟩ := h; hps.mem_diff_crLeviDegenerateLocus

end HeisenbergRegularityAndLevi

end TauCeti
