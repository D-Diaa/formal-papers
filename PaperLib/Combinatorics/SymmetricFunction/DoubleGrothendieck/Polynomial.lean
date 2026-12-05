module

public import PaperLib.Combinatorics.SymmetricFunction.DoubleGrothendieck.LeftDemazure
public import PaperLib.Combinatorics.DoubleSchubert.Polynomial

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Double Grothendieck Polynomials: Stability, Demazure Actions, Vanishing, and Basis Theorem

Constructs the top double Grothendieck polynomials $\Gamma_n(x; t)$, double Grothendieck
polynomials $\mathfrak{G}_w(x; t) \in \mathcal{A}_R[x]$, and single Grothendieck polynomials
$\mathfrak{G}_w(x) \in R[\beta][x]$ ($w \in S_\infty$) over an arbitrary commutative ring $R$, and
establishes their core algebraic theory:

* **Top polynomials, stability, and base change**: `topDoubleGrothendieck`, the stability step
  $\pi_{w_0(n) w_0(n+1)}(\Gamma_{n+1}) = \Gamma_n$, word- and rank-independent
  `doubleGrothendieck`, `singleGrothendieck`, and functoriality under `mapSinglePoly`.
* **Right, shifted, and left $\beta$-Demazure actions**: `betaDemazure_doubleGrothendieck`,
  `shiftedBetaDemazure_doubleGrothendieck`, `leftDemazureSinglePoly_doubleGrothendieck`, and
  transported left Demazure actions on $\mathcal{B}_R[x]$ via `inlSinglePolyHom` and
  `inrSinglePolyHom`.
* **Bruhat fixed-point vanishing and unitriangularity**:
  `evalPermSingleHom_doubleGrothendieck_eq_zero` for $w \not\le \sigma$ in strong Bruhat order,
  diagonal vanishing $\mathrm{diag}_t(\mathfrak{G}_w) = \delta_{w, 1}$, and shifted-Demazure
  unitriangularity $\mathrm{diag}_t(\widehat{\pi}_u(\mathfrak{G}_w)) = \delta_{u, w}$ for
  $\ell(u) \le \ell(w)$ over both $\mathcal{A}_R$ and $\mathcal{B}_R$.
* **Staircase submodules and free module bases**: `staircaseSubmodule`, `staircaseBasis`,
  `doubleGrothendieckBasis` of $\mathcal{A}_R[x]$ over $\mathcal{A}_R$, and `doubleGrothPolyBasis`
  of $\mathcal{B}_R[x]$ over $\mathcal{B}_R$.
* **Cohomology and multiplicative specializations**: $\beta = 0$ recovery of double and single
  Schubert polynomials (`betaZeroSinglePolyHom_doubleGrothendieck`, `betaZero_singleGrothendieck`)
  and multiplicative Knutson–Zinn-Justin specializations (`kzjSinglePolyHom_topDoubleGrothendieck`,
  `kzjSinglePolyHom_betaDemazure`).

## Main declarations

* `mapSinglePoly`, `topDoubleGrothendieck`,
  `betaDemazurePerm_longestPerm_mul_succ_topDoubleGrothendieck`, `doubleGrothendieck`,
  `doubleGrothendieck_eq_of_mem_symmSubgroup`, `singleGrothendieck`,
  `mapSinglePoly_doubleGrothendieck`.
* `betaDemazure_doubleGrothendieck`, `shiftedBetaDemazure_doubleGrothendieck`,
  `leftDemazureSinglePoly_doubleGrothendieck`,
  `leftDemazureTPoly_inlSinglePolyHom_doubleGrothendieck`,
  `leftDemazureYPoly_inrSinglePolyHom_doubleGrothendieck`.
* `evalPermSingleHom_doubleGrothendieck_eq_zero`, `evalDiagSingleHom_doubleGrothendieck`,
  `evalDiagPolyHom_inlSinglePolyHom_doubleGrothendieck`,
  `evalDiagSingleHom_shiftedBetaDemazurePerm_doubleGrothendieck`,
  `evalDiagPolyHom_shiftedBetaDemazurePerm_inlSinglePolyHom_doubleGrothendieck`.
* `staircaseSubmodule`, `doubleGrothendieck_mem_staircaseSubmodule`, `staircaseBasis`,
  `doubleGrothendieck_linearIndependent`, `doubleGrothendieckBasis`,
  `inlSinglePolyHom_doubleGrothendieck_linearIndependent`, `doubleGrothPolyBasis`.
* `betaZeroSinglePolyHom_doubleGrothendieck`, `betaZero_singleGrothendieck`,
  `kzjSinglePolyHom_topDoubleGrothendieck`, `kzjSinglePolyHom_betaDemazure`.

## References

* W. Fulton and A. Lascoux, *A Pieri formula in the Grothendieck ring of a flag bundle*,
  Duke Math. J. 76(3) (1994), 711–729, DOI `10.1215/s0012-7094-94-07627-8`.
* W. Fulton and P. Pragacz, *Schubert Varieties and Degeneracy Loci*,
  Springer (1998), DOI `10.1007/bfb0096380`.
* A. Knutson and E. Miller, *Gröbner geometry of Schubert polynomials*,
  Ann. of Math. 161(3) (2005), 1245–1318, DOI `10.4007/annals.2005.161.1245`.
* E. Miller and B. Sturmfels, *Combinatorial Commutative Algebra*,
  Springer (2005), DOI `10.1007/b138602`.
* C. Lenart, S. Robinson, and F. Sottile, *Grothendieck polynomials via permutation patterns
  and chains in the Bruhat order*, Amer. J. Math. 128(4) (2006), 805–848,
  DOI `10.1353/ajm.2006.0034`.
-/

public section

namespace PaperLib.Combinatorics.DoubleGrothendieck

open Combinatorics.DoubleSchubert TauCeti

/-! ### Base change, top double Grothendieck polynomials, and stability -/

section TopAndStability

section BaseChange

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- Coefficientwise base change $\mathcal{A}_R[x] \to \mathcal{A}_{R'}[x]$ induced by a ring
homomorphism $\varphi : R \to R'$. -/
@[expose] noncomputable def mapSinglePoly (φ : R →+* R') :
    DoubleGrothSinglePoly R →+* DoubleGrothSinglePoly R' :=
  MvPolynomial.map (mapSingleCoeff φ)

lemma mapSinglePoly_def (φ : R →+* R') : mapSinglePoly φ = MvPolynomial.map (mapSingleCoeff φ) :=
  rfl

@[simp, grind =] lemma mapSinglePoly_C (φ : R →+* R') (c : DoubleGrothSingleCoeff R) :
    mapSinglePoly φ (MvPolynomial.C c) = MvPolynomial.C (mapSingleCoeff φ c) :=
  MvPolynomial.map_C _ _

@[simp, grind =] lemma mapSinglePoly_betaSinglePoly (φ : R →+* R') :
    mapSinglePoly φ (betaSinglePoly R) = betaSinglePoly R' := by
  simp [mapSinglePoly_def, betaSinglePoly_def]

@[simp, grind =] lemma mapSinglePoly_xSinglePoly (φ : R →+* R') (i : ℕ) :
    mapSinglePoly φ (xSinglePoly R i) = xSinglePoly R' i := by
  simp [mapSinglePoly_def, xSinglePoly_def]

@[simp, grind =] lemma mapSinglePoly_tSinglePoly (φ : R →+* R') (j : ℕ) :
    mapSinglePoly φ (tSinglePoly R j) = tSinglePoly R' j := by
  simp [mapSinglePoly_def, tSinglePoly_def]

@[simp, grind =] lemma mapSinglePoly_xSubTSingle (φ : R →+* R') (i j : ℕ) :
    mapSinglePoly φ (xSubTSingle R i j) = xSubTSingle R' i j := by
  rw [xSubTSingle_def, xSubTSingle_def, map_fglSub]; simp

end BaseChange

variable {R : Type*} [CommRing R]

/-- Action of $\pi_r$ on the formal group factor $x_r \ominus_\beta t_j$:
$\pi_r(x_r \ominus_\beta t_j) = 1$. -/
@[simp, grind =] theorem betaDemazure_xSubTSingle_self (r j : ℕ) :
    betaDemazure (DoubleGrothSingleCoeff R) (betaSingle R) r (xSubTSingle R r j) = 1 := by
  rw [betaDemazure_eq_iff, permAlgHom_simpleReflection, rename_xSubTSingle, Equiv.swap_apply_left,
    mul_one]
  simpa only [xSubTSingle_def, betaSinglePoly_def, xSinglePoly_def, tSinglePoly_def] using
    (one_add_mul_fglSub_sub (betaSinglePoly R) (xSinglePoly R r) (xSinglePoly R (r + 1))
      (tSinglePoly R j) (isUnit_one_add_beta_mul_tSinglePoly R j)).symm

private lemma permAlgHom_simpleReflection_prod_xSubTSingle {S : Finset (ℕ × ℕ)} {r : ℕ}
    (hS : ∀ a b, (a, b) ∈ S ↔ (Equiv.swap r (r + 1) a, b) ∈ S) :
    permAlgHom (DoubleGrothSingleCoeff R) (simpleReflection r)
        (∏ p ∈ S, xSubTSingle R p.1 p.2) =
      ∏ p ∈ S, xSubTSingle R p.1 p.2 := by
  rw [permAlgHom_simpleReflection, map_prod]
  refine Finset.prod_bij (fun p _ ↦ (Equiv.swap r (r + 1) p.1, p.2))
    (fun ⟨a, b⟩ hp ↦ (hS a b).mp hp)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by
      rw [Prod.mk.injEq] at h; exact Prod.ext ((Equiv.swap r (r + 1)).injective h.1) h.2)
    (fun ⟨a, b⟩ hq ↦ ⟨(Equiv.swap r (r + 1) a, b),
      (hS _ b).mpr (by rwa [Equiv.swap_apply_self]),
      Prod.ext (Equiv.swap_apply_self r (r + 1) a) rfl⟩)
    (fun _ _ ↦ by simp)

variable (R) in
/-- The top double Grothendieck polynomial
$\Gamma_n(x; t) = \prod_{i + j < n} (x_i \ominus_\beta t_j) \in \mathcal{A}_R[x]$. -/
@[expose] noncomputable def topDoubleGrothendieck (n : ℕ) : DoubleGrothSinglePoly R :=
  ∏ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 + p.2 < n),
    xSubTSingle R p.1 p.2

variable (R) in
lemma topDoubleGrothendieck_def (n : ℕ) :
    topDoubleGrothendieck R n =
      ∏ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 + p.2 < n),
        xSubTSingle R p.1 p.2 := rfl

@[simp, grind =] theorem topDoubleGrothendieck_zero : topDoubleGrothendieck R 0 = 1 := by
  simp [topDoubleGrothendieck_def]

/-- Evaluation of the first top double Grothendieck polynomial:
$\Gamma_1(x; t) = x_0 \ominus_\beta t_0$. -/
theorem topDoubleGrothendieck_one : topDoubleGrothendieck R 1 = xSubTSingle R 0 0 := by
  rw [topDoubleGrothendieck_def, show ((Finset.range 1 ×ˢ Finset.range 1).filter
      (fun p ↦ p.1 + p.2 < 1)) = {(0, 0)} by ext ⟨a, b⟩; simp, Finset.prod_singleton]

/-- Under $\beta = 0$, $\Gamma_n(x; t)$ specializes to $\Delta_n(x; y)$. -/
theorem betaZeroSinglePolyHom_topDoubleGrothendieck (n : ℕ) :
    betaZeroSinglePolyHom R (topDoubleGrothendieck R n) = topDoubleSchubert R n := by
  simp [topDoubleGrothendieck_def, topDoubleSchubert_def, map_prod]

/-- Base change of `topDoubleGrothendieck` under any ring homomorphism $\varphi : R \to R'$. -/
theorem mapSinglePoly_topDoubleGrothendieck {R' : Type*} [CommRing R'] (φ : R →+* R') (n : ℕ) :
    mapSinglePoly φ (topDoubleGrothendieck R n) = topDoubleGrothendieck R' n := by
  simp [topDoubleGrothendieck_def, map_prod]

private noncomputable def grothStabFinset (n r : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    fun p ↦ p.1 + p.2 < n ∨ (r ≤ p.1 ∧ p.1 + p.2 = n)

variable (R) in
private noncomputable def grothStabProd (n r : ℕ) : DoubleGrothSinglePoly R :=
  ∏ p ∈ grothStabFinset n r, xSubTSingle R p.1 p.2

private lemma betaDemazure_grothStabProd {n r : ℕ} (hr : r ≤ n) :
    betaDemazure (DoubleGrothSingleCoeff R) (betaSingle R) r (grothStabProd R n r) =
      grothStabProd R n (r + 1) := by
  have hnotmem : (r, n - r) ∉ grothStabFinset n (r + 1) := by simp [grothStabFinset]; omega
  have hinsert : grothStabFinset n r = insert (r, n - r) (grothStabFinset n (r + 1)) := by
    ext ⟨i, j⟩; simp [grothStabFinset]; omega
  have hsymm : permAlgHom (DoubleGrothSingleCoeff R) (simpleReflection r)
      (grothStabProd R n (r + 1)) = grothStabProd R n (r + 1) :=
    permAlgHom_simpleReflection_prod_xSubTSingle fun a b ↦ by
      simp only [grothStabFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Equiv.swap_apply_def]; split_ifs <;> omega
  rw [grothStabProd, hinsert, Finset.prod_insert hnotmem, ← grothStabProd, mul_comm,
    betaDemazure_mul_of_permAlgHom_eq _ hsymm, betaDemazure_xSubTSingle_self, mul_one]

private lemma choose_two_succ (n : ℕ) : (n + 1 + 1).choose 2 = (n + 1).choose 2 + (n + 1) := by
  rw [Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right, add_comm]

private lemma coxeterLength_longestPerm_mul_longestPerm_succ (n : ℕ) :
    coxeterLength (longestPerm n * longestPerm (n + 1)) = n + 1 := by
  have hadd := coxeterLength_inv_mul_longestPerm_add
    (symmSubgroup_mono (Nat.le_succ (n + 1)) (longestPerm_mem_symmSubgroup n))
  rw [longestPerm_inv, coxeterLength_longestPerm, choose_two_succ] at hadd; omega

/-- **Stability step** for top double Grothendieck polynomials:
$\pi_{w_0(n) w_0(n + 1)}(\Gamma_{n + 1}(x; t)) = \Gamma_n(x; t)$. -/
theorem betaDemazurePerm_longestPerm_mul_succ_topDoubleGrothendieck (n : ℕ) :
    betaDemazurePerm (DoubleGrothSingleCoeff R) (betaSingle R)
        (longestPerm n * longestPerm (n + 1)) (topDoubleGrothendieck R (n + 1)) =
      topDoubleGrothendieck R n := by
  have hstep : ∀ k ≤ n + 1,
      (((List.range k).reverse.map
          (betaDemazure (DoubleGrothSingleCoeff R) (betaSingle R))).prod) (grothStabProd R n 0) =
        grothStabProd R n k := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons, List.prod_cons, mul_apply_eq_comp, ih (by omega)]
      exact betaDemazure_grothStabProd (by omega)
  have h0 : grothStabProd R n 0 = topDoubleGrothendieck R (n + 1) := by
    rw [grothStabProd, topDoubleGrothendieck_def]; congr 1; ext ⟨i, j⟩; simp [grothStabFinset]
    omega
  have h1 : grothStabProd R n (n + 1) = topDoubleGrothendieck R n := by
    rw [grothStabProd, topDoubleGrothendieck_def]; congr 1; ext ⟨i, j⟩; simp [grothStabFinset]
    omega
  rw [betaDemazurePerm_eq_prod_of_reduced _ (longestPerm_mul_longestPerm_succ n).symm
    (by simp [coxeterLength_longestPerm_mul_longestPerm_succ]), ← h0, hstep (n + 1) le_rfl, h1]

private lemma betaDemazurePerm_topDoubleGrothendieck_of_le {m n : ℕ} (hmn : m ≤ n) {w : SymmInf}
    (hw : w ∈ symmSubgroup (m + 1)) :
    betaDemazurePerm (DoubleGrothSingleCoeff R) (betaSingle R) (w⁻¹ * longestPerm n)
        (topDoubleGrothendieck R n) =
      betaDemazurePerm (DoubleGrothSingleCoeff R) (betaSingle R) (w⁻¹ * longestPerm m)
        (topDoubleGrothendieck R m) := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ k hmk ih =>
    have hwk : w ∈ symmSubgroup (k + 1) := symmSubgroup_mono (by omega) hw
    have hfac : w⁻¹ * longestPerm (k + 1) =
        (w⁻¹ * longestPerm k) * (longestPerm k * longestPerm (k + 1)) := by
      rw [mul_assoc, ← mul_assoc (longestPerm k), longestPerm_mul_self, one_mul]
    have h1 := coxeterLength_inv_mul_longestPerm_add hwk
    have h2 := coxeterLength_inv_mul_longestPerm_add (symmSubgroup_mono (Nat.le_succ (k + 1)) hwk)
    have h3 := coxeterLength_longestPerm_mul_longestPerm_succ k
    have h4 := choose_two_succ k
    rw [hfac, ← betaDemazurePerm_mul_of_length_add_apply _ (by rw [← hfac]; omega),
      betaDemazurePerm_longestPerm_mul_succ_topDoubleGrothendieck, ih]

variable (R) in
/-- The double Grothendieck polynomial $\mathfrak{G}_w(x; t) \in \mathcal{A}_R[x]$ for
$w \in S_\infty$, defined by $\pi_{w^{-1} w_0(n)}(\Gamma_n(x; t))$ for any $n$ with
$w \in S_{n+1}$. -/
@[expose] noncomputable def doubleGrothendieck (w : SymmInf) : DoubleGrothSinglePoly R :=
  betaDemazurePerm (DoubleGrothSingleCoeff R) (betaSingle R)
    (w⁻¹ * longestPerm (Classical.choose (exists_mem_symmSubgroup w)))
    (topDoubleGrothendieck R (Classical.choose (exists_mem_symmSubgroup w)))

variable (R) in
lemma doubleGrothendieck_def (w : SymmInf) :
    doubleGrothendieck R w =
      betaDemazurePerm (DoubleGrothSingleCoeff R) (betaSingle R)
        (w⁻¹ * longestPerm (Classical.choose (exists_mem_symmSubgroup w)))
        (topDoubleGrothendieck R (Classical.choose (exists_mem_symmSubgroup w))) := rfl

variable (R) in
/-- The single Grothendieck polynomial
$\mathfrak{G}_w(x) = \mathrm{ev}_{t = 0}(\mathfrak{G}_w(x; t)) \in R[\beta][x]$. -/
@[expose] noncomputable def singleGrothendieck (w : SymmInf) : MvPolynomial ℕ (Polynomial R) :=
  tZeroSinglePolyHom R (doubleGrothendieck R w)

variable (R) in
lemma singleGrothendieck_def (w : SymmInf) :
    singleGrothendieck R w = tZeroSinglePolyHom R (doubleGrothendieck R w) := rfl

/-- **Stability**: for every $n \in \mathbb{N}_0$ with $w \in S_{n+1}$,
$\mathfrak{G}_w(x; t) = \pi_{w^{-1} w_0(n)}(\Gamma_n(x; t))$. -/
theorem doubleGrothendieck_eq_of_mem_symmSubgroup {n : ℕ} {w : SymmInf}
    (hw : w ∈ symmSubgroup (n + 1)) :
    doubleGrothendieck R w =
      betaDemazurePerm (DoubleGrothSingleCoeff R) (betaSingle R) (w⁻¹ * longestPerm n)
        (topDoubleGrothendieck R n) := by
  set m := Classical.choose (exists_mem_symmSubgroup w)
  have hm : w ∈ symmSubgroup (m + 1) :=
    symmSubgroup_mono (Nat.le_succ m) (Classical.choose_spec (exists_mem_symmSubgroup w))
  rw [doubleGrothendieck_def]
  exact (betaDemazurePerm_topDoubleGrothendieck_of_le (R := R) (le_max_left m n) hm).symm.trans
    (betaDemazurePerm_topDoubleGrothendieck_of_le (R := R) (le_max_right m n) hw)

/-- Normalization at the identity: $\mathfrak{G}_1(x; t) = 1$. -/
@[simp, grind =] theorem doubleGrothendieck_one : doubleGrothendieck R 1 = 1 := by
  rw [doubleGrothendieck_eq_of_mem_symmSubgroup (n := 0) (one_mem (symmSubgroup 1)),
    inv_one, one_mul, longestPerm_zero, topDoubleGrothendieck_zero, betaDemazurePerm_one,
    one_apply_eq_self]

/-- Top double Grothendieck identity: $\mathfrak{G}_{w_0(n)}(x; t) = \Gamma_n(x; t)$. -/
@[simp, grind =] theorem doubleGrothendieck_longestPerm (n : ℕ) :
    doubleGrothendieck R (longestPerm n) = topDoubleGrothendieck R n := by
  rw [doubleGrothendieck_eq_of_mem_symmSubgroup (longestPerm_mem_symmSubgroup n),
    inv_mul_cancel, betaDemazurePerm_one, one_apply_eq_self]

/-- Simple reflection evaluation: $\mathfrak{G}_{s_0}(x; t) = x_0 \ominus_\beta t_0$. -/
theorem doubleGrothendieck_simpleReflection_zero :
    doubleGrothendieck R (simpleReflection 0) = xSubTSingle R 0 0 := by
  rw [← longestPerm_one, doubleGrothendieck_longestPerm, topDoubleGrothendieck_one]

/-- Normalization of single Grothendieck polynomials at the identity: $\mathfrak{G}_1(x) = 1$. -/
@[simp, grind =] theorem singleGrothendieck_one : singleGrothendieck R 1 = 1 := by
  rw [singleGrothendieck_def, doubleGrothendieck_one, map_one]

/-- Simple reflection evaluation for single Grothendieck polynomials:
$\mathfrak{G}_{s_0}(x) = x_0$. -/
theorem singleGrothendieck_simpleReflection_zero :
    singleGrothendieck R (simpleReflection 0) = MvPolynomial.X 0 := by
  rw [singleGrothendieck_def, doubleGrothendieck_simpleReflection_zero,
    tZeroSinglePolyHom_xSubTSingle]

/-- Base change of `doubleGrothendieck` under any ring homomorphism $\varphi : R \to R'$. -/
theorem mapSinglePoly_doubleGrothendieck {R' : Type*} [CommRing R'] (φ : R →+* R') (w : SymmInf) :
    mapSinglePoly φ (doubleGrothendieck R w) = doubleGrothendieck R' w := by
  obtain ⟨n, hn⟩ := exists_mem_symmSubgroup w
  have hw : w ∈ symmSubgroup (n + 1) := symmSubgroup_mono (Nat.le_succ n) hn
  rw [doubleGrothendieck_eq_of_mem_symmSubgroup hw, doubleGrothendieck_eq_of_mem_symmSubgroup hw,
    mapSinglePoly_def, map_betaDemazurePerm, mapSingleCoeff_betaSingle, ← mapSinglePoly_def,
    mapSinglePoly_topDoubleGrothendieck]

end TopAndStability

/-! ### Right and shifted $\beta$-Demazure actions -/

section RightAndShiftedDemazure

variable {R : Type*} [CommRing R]

private lemma coxeterLength_mul_simpleReflection_ne (w : SymmInf) (i : ℕ) :
    coxeterLength (w * simpleReflection i) ≠ coxeterLength w := by
  rcases lt_or_gt_of_ne ((w : Equiv.Perm ℕ).injective.ne (Nat.ne_of_lt (Nat.lt_succ_self i))) with
    h | h
  · exact (coxeterLength_lt_mul_simpleReflection_iff.mpr h).ne'
  · exact (coxeterLength_mul_simpleReflection_lt_iff.mpr h).ne

/-- Right $\beta$-Demazure action on double Grothendieck polynomials:
$\pi_i(\mathfrak{G}_w) = \mathfrak{G}_{w s_i}$ if $\ell(w s_i) < \ell(w)$ and
$-\beta \cdot \mathfrak{G}_w$ otherwise. -/
theorem betaDemazure_doubleGrothendieck (w : SymmInf) (i : ℕ) :
    betaDemazure (DoubleGrothSingleCoeff R) (betaSingle R) i (doubleGrothendieck R w) =
      if coxeterLength (w * simpleReflection i) < coxeterLength w then
        doubleGrothendieck R (w * simpleReflection i)
      else
        (-betaSingle R) • doubleGrothendieck R w := by
  obtain ⟨n₀, hn₀⟩ := exists_mem_symmSubgroup w
  set n := max n₀ (i + 1)
  have hw : w ∈ symmSubgroup (n + 1) := symmSubgroup_mono (by omega) hn₀
  have hsi : simpleReflection i ∈ symmSubgroup (n + 1) :=
    (simpleReflection_mem_symmSubgroup_iff i (n + 1)).mpr (by omega)
  have hws : w * simpleReflection i ∈ symmSubgroup (n + 1) := mul_mem hw hsi
  have hprod : simpleReflection i * (w⁻¹ * longestPerm n) =
      (w * simpleReflection i)⁻¹ * longestPerm n := by simp [mul_assoc]
  have h1 := coxeterLength_inv_mul_longestPerm_add hw
  have h2 := coxeterLength_inv_mul_longestPerm_add hws
  have hne := coxeterLength_mul_simpleReflection_ne w i
  rw [doubleGrothendieck_eq_of_mem_symmSubgroup hw, doubleGrothendieck_eq_of_mem_symmSubgroup hws]
  split_ifs with hlt
  · rw [betaDemazure_mul_betaDemazurePerm_of_lt_apply _ (by rw [hprod]; omega), hprod]
  · exact betaDemazure_mul_betaDemazurePerm_of_gt_apply _ (by rw [hprod]; omega) _

/-- Right descent branch of $\pi_i(\mathfrak{G}_w)$: if $\ell(w s_i) < \ell(w)$, then
$\pi_i(\mathfrak{G}_w) = \mathfrak{G}_{w s_i}$. -/
theorem betaDemazure_doubleGrothendieck_of_lt {w : SymmInf} {i : ℕ}
    (h : coxeterLength (w * simpleReflection i) < coxeterLength w) :
    betaDemazure (DoubleGrothSingleCoeff R) (betaSingle R) i (doubleGrothendieck R w) =
      doubleGrothendieck R (w * simpleReflection i) := by
  rw [betaDemazure_doubleGrothendieck, ite_eq_left h]

/-- Right ascent branch of $\pi_i(\mathfrak{G}_w)$: if $\ell(w) < \ell(w s_i)$, then
$\pi_i(\mathfrak{G}_w) = (-\beta) \cdot \mathfrak{G}_w$. -/
theorem betaDemazure_doubleGrothendieck_of_gt {w : SymmInf} {i : ℕ}
    (h : coxeterLength w < coxeterLength (w * simpleReflection i)) :
    betaDemazure (DoubleGrothSingleCoeff R) (betaSingle R) i (doubleGrothendieck R w) =
      (-betaSingle R) • doubleGrothendieck R w := by
  rw [betaDemazure_doubleGrothendieck, ite_eq_right (not_lt.mpr h.le)]

/-- Shifted $\beta$-Demazure action on double Grothendieck polynomials:
$\widehat{\pi}_i(\mathfrak{G}_w) = \mathfrak{G}_{w s_i} + \beta \cdot \mathfrak{G}_w$ if
$\ell(w s_i) < \ell(w)$ and $0$ otherwise. -/
theorem shiftedBetaDemazure_doubleGrothendieck (w : SymmInf) (i : ℕ) :
    shiftedBetaDemazure (DoubleGrothSingleCoeff R) (betaSingle R) i (doubleGrothendieck R w) =
      if coxeterLength (w * simpleReflection i) < coxeterLength w then
        doubleGrothendieck R (w * simpleReflection i) + betaSingle R • doubleGrothendieck R w
      else 0 := by
  rw [shiftedBetaDemazure_apply, betaDemazure_doubleGrothendieck]
  split_ifs
  · rfl
  · rw [neg_smul, neg_add_cancel]

/-- Right descent branch of $\widehat{\pi}_i(\mathfrak{G}_w)$: if $\ell(w s_i) < \ell(w)$, then
$\widehat{\pi}_i(\mathfrak{G}_w) = \mathfrak{G}_{w s_i} + \beta \cdot \mathfrak{G}_w$. -/
theorem shiftedBetaDemazure_doubleGrothendieck_of_lt {w : SymmInf} {i : ℕ}
    (h : coxeterLength (w * simpleReflection i) < coxeterLength w) :
    shiftedBetaDemazure (DoubleGrothSingleCoeff R) (betaSingle R) i (doubleGrothendieck R w) =
      doubleGrothendieck R (w * simpleReflection i) + betaSingle R • doubleGrothendieck R w := by
  rw [shiftedBetaDemazure_doubleGrothendieck, ite_eq_left h]

/-- Right ascent branch of $\widehat{\pi}_i(\mathfrak{G}_w)$: if $\ell(w) < \ell(w s_i)$, then
$\widehat{\pi}_i(\mathfrak{G}_w) = 0$. -/
theorem shiftedBetaDemazure_doubleGrothendieck_of_gt {w : SymmInf} {i : ℕ}
    (h : coxeterLength w < coxeterLength (w * simpleReflection i)) :
    shiftedBetaDemazure (DoubleGrothSingleCoeff R) (betaSingle R) i (doubleGrothendieck R w) =
      0 := by
  rw [shiftedBetaDemazure_doubleGrothendieck, ite_eq_right (not_lt.mpr h.le)]

end RightAndShiftedDemazure

/-! ### Left $\beta$-Demazure action -/

section LeftDemazureAction

variable {R : Type*} [CommRing R]

private lemma coxeterLength_simpleReflection_mul_lt_iff (w : SymmInf) (i : ℕ) :
    coxeterLength (simpleReflection i * w) < coxeterLength w ↔
      ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) (i + 1) < ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) i := by
  rw [← coxeterLength_inv (simpleReflection i * w), mul_inv_rev, simpleReflection_inv,
    ← coxeterLength_inv w, coxeterLength_mul_simpleReflection_lt_iff]

private lemma coxeterLength_lt_simpleReflection_mul_iff (w : SymmInf) (i : ℕ) :
    coxeterLength w < coxeterLength (simpleReflection i * w) ↔
      ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) i < ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) (i + 1) := by
  rw [← coxeterLength_inv (simpleReflection i * w), mul_inv_rev, simpleReflection_inv,
    ← coxeterLength_inv w, coxeterLength_lt_mul_simpleReflection_iff]

private lemma coxeterLength_simpleReflection_mul_add_one_of_lt {w : SymmInf} {i : ℕ}
    (h : coxeterLength (simpleReflection i * w) < coxeterLength w) :
    coxeterLength (simpleReflection i * w) + 1 = coxeterLength w := by
  rw [← coxeterLength_inv (simpleReflection i * w), mul_inv_rev, simpleReflection_inv,
    ← coxeterLength_inv w]
  exact coxeterLength_mul_simpleReflection_add_one_of_gt
    ((coxeterLength_simpleReflection_mul_lt_iff w i).mp h)

private lemma coxeterLength_simpleReflection_mul_eq_add_one_of_gt {w : SymmInf} {i : ℕ}
    (h : coxeterLength w < coxeterLength (simpleReflection i * w)) :
    coxeterLength (simpleReflection i * w) = coxeterLength w + 1 := by
  rw [← coxeterLength_inv (simpleReflection i * w), mul_inv_rev, simpleReflection_inv,
    ← coxeterLength_inv w]
  exact coxeterLength_mul_simpleReflection_of_lt
    ((coxeterLength_lt_simpleReflection_mul_iff w i).mp h)

private lemma coxeterLength_simpleReflection_mul_ne (w : SymmInf) (i : ℕ) :
    coxeterLength (simpleReflection i * w) ≠ coxeterLength w := by
  rw [← coxeterLength_inv (simpleReflection i * w), mul_inv_rev, simpleReflection_inv,
    ← coxeterLength_inv w]
  exact coxeterLength_mul_simpleReflection_ne w⁻¹ i

private lemma longestPerm_mul_simpleReflection_eq {n i : ℕ} (hi : i < n) :
    longestPerm n * simpleReflection (n - 1 - i) = simpleReflection i * longestPerm n := by
  ext x
  simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, coe_simpleReflection,
    Equiv.swap_apply_def]
  by_cases hx : x ≤ n
  · rw [longestPerm_apply_of_le hx]
    split_ifs <;> rw [longestPerm_apply_of_le (by omega)] <;> omega
  · have hgt : n < x := Nat.lt_of_not_ge hx
    rw [ite_eq_right (by omega), ite_eq_right (by omega), longestPerm_apply_of_gt hgt,
      ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma swapTSinglePolyEquiv_prod_xSubTSingle {S : Finset (ℕ × ℕ)} {i : ℕ}
    (hS : ∀ a b, (a, b) ∈ S ↔ (a, Equiv.swap i (i + 1) b) ∈ S) :
    swapTSinglePolyEquiv R i (∏ p ∈ S, xSubTSingle R p.1 p.2) =
      ∏ p ∈ S, xSubTSingle R p.1 p.2 := by
  rw [map_prod]
  refine Finset.prod_bij (fun p _ ↦ (p.1, Equiv.swap i (i + 1) p.2))
    (fun ⟨a, b⟩ hp ↦ (hS a b).mp hp)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by
      rw [Prod.mk.injEq] at h; exact Prod.ext h.1 ((Equiv.swap i (i + 1)).injective h.2))
    (fun ⟨a, b⟩ hq ↦ ⟨(a, Equiv.swap i (i + 1) b),
      (hS a _).mpr (by rwa [Equiv.swap_apply_self]),
      Prod.ext rfl (Equiv.swap_apply_self i (i + 1) b)⟩)
    (fun p _ ↦ swapTSinglePolyEquiv_xSubTSingle i p.1 p.2)

private lemma leftDemazureSinglePoly_topDoubleGrothendieck {n i : ℕ} (hi : i < n) :
    leftDemazureSinglePoly R i (topDoubleGrothendieck R n) =
      doubleGrothendieck R (simpleReflection i * longestPerm n) := by
  set r := n - 1 - i
  set T : Finset (ℕ × ℕ) :=
    (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 + p.2 < n)
  set S : Finset (ℕ × ℕ) := T.erase (r, i)
  have hmem : (r, i) ∈ T := by simp [T, r]; omega
  have htop : topDoubleGrothendieck R n =
      xSubTSingle R r i * ∏ p ∈ S, xSubTSingle R p.1 p.2 := by
    rw [topDoubleGrothendieck_def, ← Finset.mul_prod_erase T _ hmem]
  have hswapT : swapTSinglePolyEquiv R i (∏ p ∈ S, xSubTSingle R p.1 p.2) =
      ∏ p ∈ S, xSubTSingle R p.1 p.2 :=
    swapTSinglePolyEquiv_prod_xSubTSingle fun a b ↦ by
      simp only [S, T, Finset.mem_erase, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Equiv.swap_apply_def, ne_eq, Prod.mk.injEq, r]
      split_ifs <;> omega
  have hswapX : permAlgHom (DoubleGrothSingleCoeff R) (simpleReflection r)
      (∏ p ∈ S, xSubTSingle R p.1 p.2) = ∏ p ∈ S, xSubTSingle R p.1 p.2 :=
    permAlgHom_simpleReflection_prod_xSubTSingle fun a b ↦ by
      simp only [S, T, Finset.mem_erase, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Equiv.swap_apply_def, ne_eq, Prod.mk.injEq, r]
      split_ifs <;> omega
  have hlt : coxeterLength (longestPerm n * simpleReflection r) < coxeterLength (longestPerm n) :=
    coxeterLength_mul_simpleReflection_lt_iff.mpr <| by
      rw [longestPerm_apply_of_le (by omega), longestPerm_apply_of_le (by omega)]; omega
  have hpi : betaDemazure (DoubleGrothSingleCoeff R) (betaSingle R) r
      (topDoubleGrothendieck R n) = ∏ p ∈ S, xSubTSingle R p.1 p.2 := by
    rw [htop, mul_comm, betaDemazure_mul_of_permAlgHom_eq _ hswapX,
      betaDemazure_xSubTSingle_self, mul_one]
  rw [← longestPerm_mul_simpleReflection_eq hi, ← betaDemazure_doubleGrothendieck_of_lt hlt,
    doubleGrothendieck_longestPerm, hpi, htop,
    leftDemazureSinglePoly_xSubTSingle_mul_of_swap_eq i r hswapT]

private lemma simpleReflection_mul_eq_of_descent_swap {w : SymmInf} {i j : ℕ}
    (hw_asc : coxeterLength w < coxeterLength (simpleReflection i * w))
    (hz_desc : coxeterLength (simpleReflection i * (w * simpleReflection j)) <
      coxeterLength (w * simpleReflection j)) :
    simpleReflection i * (w * simpleReflection j) = w := by
  have h1 : ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) i < ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) (i + 1) :=
    (coxeterLength_lt_simpleReflection_mul_iff w i).mp hw_asc
  have h2 : Equiv.swap j (j + 1) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) (i + 1)) <
      Equiv.swap j (j + 1) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) i) := by
    have h := (coxeterLength_simpleReflection_mul_lt_iff (w * simpleReflection j) i).mp hz_desc
    simpa only [mul_inv_rev, simpleReflection_inv, Subgroup.coe_mul, Equiv.Perm.coe_mul,
      Function.comp_apply, coe_simpleReflection] using h
  set a := ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) i
  set b := ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) (i + 1)
  have hab : a = j ∧ b = j + 1 := by
    simp only [Equiv.swap_apply_def] at h2; split_ifs at h2 <;> omega
  have hwj : (w : Equiv.Perm ℕ) j = i := by
    rw [← hab.1]; exact (w : Equiv.Perm ℕ).apply_symm_apply i
  have hwj1 : (w : Equiv.Perm ℕ) (j + 1) = i + 1 := by
    rw [← hab.2]; exact (w : Equiv.Perm ℕ).apply_symm_apply (i + 1)
  ext x
  simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, coe_simpleReflection,
    Equiv.swap_apply_def]
  by_cases hxj : x = j
  · subst hxj; simp [hwj, hwj1]
  · by_cases hxj1 : x = j + 1
    · subst hxj1; simp [hwj, hwj1]
    · have hne1 : (w : Equiv.Perm ℕ) x ≠ i :=
        fun h ↦ hxj ((w : Equiv.Perm ℕ).injective (h.trans hwj.symm))
      have hne2 : (w : Equiv.Perm ℕ) x ≠ i + 1 :=
        fun h ↦ hxj1 ((w : Equiv.Perm ℕ).injective (h.trans hwj1.symm))
      simp [hxj, hxj1, hne1, hne2]

private lemma exists_rightDescent_lt_of_ne_longestPerm {n : ℕ} {u : SymmInf}
    (hu : u ∈ symmSubgroup (n + 1)) (hne : longestPerm n * u ≠ 1) :
    ∃ j < n, coxeterLength (longestPerm n * u * simpleReflection j) <
      coxeterLength (longestPerm n * u) := by
  obtain ⟨j, hj⟩ := exists_rightDescent_of_ne_one hne
  have hlu : longestPerm n * u ∈ symmSubgroup (n + 1) :=
    mul_mem (longestPerm_mem_symmSubgroup n) hu
  refine ⟨j, ?_, hj⟩
  by_contra hnot
  have hlt_perm := coxeterLength_mul_simpleReflection_lt_iff.mp hj
  by_cases hjeq : j = n
  · rw [hjeq, mem_symmSubgroup_iff.mp hlu (n + 1) le_rfl] at hlt_perm
    have := apply_lt_of_mem_symmSubgroup hlu (Nat.lt_succ_self n); omega
  · rw [mem_symmSubgroup_iff.mp hlu j (by omega),
      mem_symmSubgroup_iff.mp hlu (j + 1) (by omega)] at hlt_perm; omega

/-- **Left $\beta$-Demazure action** on double Grothendieck polynomials:
$\varpi_i(\mathfrak{G}_w) = \mathfrak{G}_{s_i w}$ if $\ell(s_i w) < \ell(w)$ and
$(-\beta) \cdot \mathfrak{G}_w$ otherwise. -/
theorem leftDemazureSinglePoly_doubleGrothendieck (w : SymmInf) (i : ℕ) :
    leftDemazureSinglePoly R i (doubleGrothendieck R w) =
      if coxeterLength (simpleReflection i * w) < coxeterLength w then
        doubleGrothendieck R (simpleReflection i * w)
      else
        (-betaSingle R) • doubleGrothendieck R w := by
  obtain ⟨n₀, hn₀⟩ := exists_mem_symmSubgroup w
  set n := max n₀ (i + 1)
  have hi : i < n := by omega
  have hw : w ∈ symmSubgroup (n + 1) := symmSubgroup_mono (by omega) hn₀
  suffices h : ∀ (k : ℕ) (u : SymmInf), u ∈ symmSubgroup (n + 1) →
      coxeterLength (u⁻¹ * longestPerm n) = k →
      leftDemazureSinglePoly R i (doubleGrothendieck R u) =
        if coxeterLength (simpleReflection i * u) < coxeterLength u then
          doubleGrothendieck R (simpleReflection i * u)
        else (-betaSingle R) • doubleGrothendieck R u from h _ w hw rfl
  intro k
  induction k with
  | zero =>
    intro u hu hk
    have hu_eq : u = longestPerm n := by
      have h1 := coxeterLength_eq_zero_iff.mp hk
      simpa [mul_assoc] using (congrArg (u * ·) h1).symm
    subst hu_eq
    have hlt : coxeterLength (simpleReflection i * longestPerm n) <
        coxeterLength (longestPerm n) := by
      rw [← longestPerm_mul_simpleReflection_eq hi, coxeterLength_mul_simpleReflection_lt_iff,
        longestPerm_apply_of_le (by omega), longestPerm_apply_of_le (by omega)]
      omega
    rw [ite_eq_left hlt, doubleGrothendieck_longestPerm,
      leftDemazureSinglePoly_topDoubleGrothendieck hi]
  | succ k ih =>
    intro u hu hk
    have hne : longestPerm n * u ≠ 1 := fun h1 ↦ by
      have hinv : u⁻¹ * longestPerm n = 1 := by
        simpa [mul_inv_rev] using congrArg Inv.inv h1
      rw [hinv, coxeterLength_one] at hk; omega
    obtain ⟨j, hjn, hj⟩ := exists_rightDescent_lt_of_ne_longestPerm hu hne
    set z := u * simpleReflection j
    have hz : z ∈ symmSubgroup (n + 1) :=
      mul_mem hu ((simpleReflection_mem_symmSubgroup_iff j (n + 1)).mpr (by omega))
    have hzk : coxeterLength (z⁻¹ * longestPerm n) = k := by
      have hlu_len : coxeterLength (longestPerm n * u) = k + 1 := by
        simpa [mul_inv_rev] using (coxeterLength_inv (u⁻¹ * longestPerm n)).trans hk
      have hstep := coxeterLength_mul_simpleReflection_add_one_of_gt
        (coxeterLength_mul_simpleReflection_lt_iff.mp hj)
      have hzinv : coxeterLength (z⁻¹ * longestPerm n) =
          coxeterLength (longestPerm n * u * simpleReflection j) := by
        rw [← coxeterLength_inv (z⁻¹ * longestPerm n), mul_inv_rev, longestPerm_inv, inv_inv,
          mul_assoc]
      omega
    have hlu_add := coxeterLength_inv_mul_longestPerm_add hu
    have hlz_add := coxeterLength_inv_mul_longestPerm_add hz
    have _hlen_z : coxeterLength z = coxeterLength u + 1 := by omega
    have hzu : z * simpleReflection j = u := by simp [z, mul_assoc]
    have hu_eq : doubleGrothendieck R u =
        betaDemazure (DoubleGrothSingleCoeff R) (betaSingle R) j (doubleGrothendieck R z) := by
      rw [betaDemazure_doubleGrothendieck_of_lt (by rw [hzu]; omega), hzu]
    rw [hu_eq, ← betaDemazure_leftDemazureSinglePoly, ih z hz hzk]
    have hsiz_ne := coxeterLength_simpleReflection_mul_ne z i
    have hsiu_ne := coxeterLength_simpleReflection_mul_ne u i
    by_cases h1 : coxeterLength (simpleReflection i * z) < coxeterLength z <;>
      by_cases h2 : coxeterLength (simpleReflection i * u) < coxeterLength u
    · rw [ite_eq_left h1, ite_eq_left h2]
      have hlen1 := coxeterLength_simpleReflection_mul_add_one_of_lt h1
      have hlen2 := coxeterLength_simpleReflection_mul_add_one_of_lt h2
      have hmul : simpleReflection i * z * simpleReflection j = simpleReflection i * u := by
        rw [mul_assoc, hzu]
      rw [betaDemazure_doubleGrothendieck_of_lt (by rw [hmul]; omega), hmul]
    · rw [ite_eq_left h1, ite_eq_right h2]
      have h2' : coxeterLength u < coxeterLength (simpleReflection i * u) :=
        lt_of_le_of_ne (not_lt.mp h2) hsiu_ne.symm
      rw [simpleReflection_mul_eq_of_descent_swap h2' h1,
        betaDemazure_doubleGrothendieck_of_gt (by omega : coxeterLength u < coxeterLength z),
        ← hu_eq]
    · exfalso
      have h1' : coxeterLength z < coxeterLength (simpleReflection i * z) :=
        lt_of_le_of_ne (not_lt.mp h1) hsiz_ne.symm
      have hlen1 := coxeterLength_simpleReflection_mul_eq_add_one_of_gt h1'
      have hlen2 := coxeterLength_simpleReflection_mul_add_one_of_lt h2
      have hle := coxeterLength_mul_le (simpleReflection i * u) (simpleReflection j)
      rw [mul_assoc, coxeterLength_simpleReflection] at hle
      change coxeterLength (simpleReflection i * z) ≤ _ at hle
      omega
    · rw [ite_eq_right h1, ite_eq_right h2, map_smul, ← hu_eq]

/-- Left descent branch of $\varpi_i(\mathfrak{G}_w)$: if $\ell(s_i w) < \ell(w)$, then
$\varpi_i(\mathfrak{G}_w) = \mathfrak{G}_{s_i w}$. -/
theorem leftDemazureSinglePoly_doubleGrothendieck_of_lt {w : SymmInf} {i : ℕ}
    (h : coxeterLength (simpleReflection i * w) < coxeterLength w) :
    leftDemazureSinglePoly R i (doubleGrothendieck R w) =
      doubleGrothendieck R (simpleReflection i * w) := by
  rw [leftDemazureSinglePoly_doubleGrothendieck, ite_eq_left h]

/-- Left ascent branch of $\varpi_i(\mathfrak{G}_w)$: if $\ell(w) < \ell(s_i w)$, then
$\varpi_i(\mathfrak{G}_w) = (-\beta) \cdot \mathfrak{G}_w$. -/
theorem leftDemazureSinglePoly_doubleGrothendieck_of_gt {w : SymmInf} {i : ℕ}
    (h : coxeterLength w < coxeterLength (simpleReflection i * w)) :
    leftDemazureSinglePoly R i (doubleGrothendieck R w) =
      (-betaSingle R) • doubleGrothendieck R w := by
  rw [leftDemazureSinglePoly_doubleGrothendieck, ite_eq_right (not_lt.mpr h.le)]

private lemma inlSinglePolyHom_neg_beta_smul (f : DoubleGrothSinglePoly R) :
    inlSinglePolyHom R ((-betaSingle R) • f) = (-betaCoeff R) • inlSinglePolyHom R f := by
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul, inlSinglePolyHom_C,
    map_neg, inlSingleHom_betaSingle]

private lemma inrSinglePolyHom_neg_beta_smul (f : DoubleGrothSinglePoly R) :
    inrSinglePolyHom R ((-betaSingle R) • f) = (-betaCoeff R) • inrSinglePolyHom R f := by
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul, inrSinglePolyHom_C,
    map_neg, inrSingleHom_betaSingle]

/-- Left $\beta$-Demazure action $\varpi_i$ on $\iota_t(\mathfrak{G}_w(x; t)) \in \mathcal{B}_R[x]$.
-/
theorem leftDemazureTPoly_inlSinglePolyHom_doubleGrothendieck (w : SymmInf) (i : ℕ) :
    leftDemazureTPoly R i (inlSinglePolyHom R (doubleGrothendieck R w)) =
      if coxeterLength (simpleReflection i * w) < coxeterLength w then
        inlSinglePolyHom R (doubleGrothendieck R (simpleReflection i * w))
      else
        (-betaCoeff R) • inlSinglePolyHom R (doubleGrothendieck R w) := by
  rw [← inlSinglePolyHom_leftDemazureSinglePoly, leftDemazureSinglePoly_doubleGrothendieck]
  split_ifs
  · rfl
  · exact inlSinglePolyHom_neg_beta_smul _

/-- Left descent branch of `leftDemazureTPoly_inlSinglePolyHom_doubleGrothendieck`. -/
theorem leftDemazureTPoly_inlSinglePolyHom_doubleGrothendieck_of_lt {w : SymmInf} {i : ℕ}
    (h : coxeterLength (simpleReflection i * w) < coxeterLength w) :
    leftDemazureTPoly R i (inlSinglePolyHom R (doubleGrothendieck R w)) =
      inlSinglePolyHom R (doubleGrothendieck R (simpleReflection i * w)) := by
  rw [leftDemazureTPoly_inlSinglePolyHom_doubleGrothendieck, ite_eq_left h]

/-- Left ascent branch of `leftDemazureTPoly_inlSinglePolyHom_doubleGrothendieck`. -/
theorem leftDemazureTPoly_inlSinglePolyHom_doubleGrothendieck_of_gt {w : SymmInf} {i : ℕ}
    (h : coxeterLength w < coxeterLength (simpleReflection i * w)) :
    leftDemazureTPoly R i (inlSinglePolyHom R (doubleGrothendieck R w)) =
      (-betaCoeff R) • inlSinglePolyHom R (doubleGrothendieck R w) := by
  rw [leftDemazureTPoly_inlSinglePolyHom_doubleGrothendieck, ite_eq_right (not_lt.mpr h.le)]

/-- Left $\beta$-Demazure action $\varphi_i$ on $\iota_y(\mathfrak{G}_w(x; t))$ in
$\mathcal{B}_R[x]$. -/
theorem leftDemazureYPoly_inrSinglePolyHom_doubleGrothendieck (w : SymmInf) (i : ℕ) :
    leftDemazureYPoly R i (inrSinglePolyHom R (doubleGrothendieck R w)) =
      if coxeterLength (simpleReflection i * w) < coxeterLength w then
        inrSinglePolyHom R (doubleGrothendieck R (simpleReflection i * w))
      else
        (-betaCoeff R) • inrSinglePolyHom R (doubleGrothendieck R w) := by
  rw [← inrSinglePolyHom_leftDemazureSinglePoly, leftDemazureSinglePoly_doubleGrothendieck]
  split_ifs
  · rfl
  · exact inrSinglePolyHom_neg_beta_smul _

/-- Left descent branch of `leftDemazureYPoly_inrSinglePolyHom_doubleGrothendieck`. -/
theorem leftDemazureYPoly_inrSinglePolyHom_doubleGrothendieck_of_lt {w : SymmInf} {i : ℕ}
    (h : coxeterLength (simpleReflection i * w) < coxeterLength w) :
    leftDemazureYPoly R i (inrSinglePolyHom R (doubleGrothendieck R w)) =
      inrSinglePolyHom R (doubleGrothendieck R (simpleReflection i * w)) := by
  rw [leftDemazureYPoly_inrSinglePolyHom_doubleGrothendieck, ite_eq_left h]

/-- Left ascent branch of `leftDemazureYPoly_inrSinglePolyHom_doubleGrothendieck`. -/
theorem leftDemazureYPoly_inrSinglePolyHom_doubleGrothendieck_of_gt {w : SymmInf} {i : ℕ}
    (h : coxeterLength w < coxeterLength (simpleReflection i * w)) :
    leftDemazureYPoly R i (inrSinglePolyHom R (doubleGrothendieck R w)) =
      (-betaCoeff R) • inrSinglePolyHom R (doubleGrothendieck R w) := by
  rw [leftDemazureYPoly_inrSinglePolyHom_doubleGrothendieck, ite_eq_right (not_lt.mpr h.le)]

end LeftDemazureAction

/-! ### Bruhat fixed-point vanishing and unitriangularity -/

section BruhatVanishingAndUnitriangularity

variable {R : Type*} [CommRing R]

private lemma exists_add_apply_lt_of_ne_revPerm {m : ℕ} {σ : Equiv.Perm (Fin (m + 1))}
    (hne : σ ≠ Fin.revPerm) : ∃ i : Fin (m + 1), i.val + (σ i).val < m := by
  by_contra hnot
  push Not at hnot
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))), (Fin.revPerm i).val ≤ (σ i).val := by
    intro i _; have hi := hnot i; simp only [Fin.revPerm_apply, Fin.val_rev]; omega
  have hsum : ∑ i : Fin (m + 1), (Fin.revPerm i).val = ∑ i : Fin (m + 1), (σ i).val := by
    rw [Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (m + 1))) Fin.val, Equiv.sum_comp σ Fin.val]
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
  exact hne (Equiv.ext fun i ↦ Fin.ext (heq i (Finset.mem_univ i)).symm)

/-- **Bruhat fixed-point vanishing**: for $w, \sigma \in S_n$ with $w \not\le \sigma$ in strong
Bruhat order, evaluating $x_i \mapsto t_{\sigma(i)}$ sends $\mathfrak{G}_w(x; t)$ to $0$. -/
theorem evalPermSingleHom_doubleGrothendieck_eq_zero {n : ℕ} {w σ : SymmInf}
    (hw : w ∈ symmSubgroup n) (hσ : σ ∈ symmSubgroup n)
    (hnot : ¬ (TauCeti.permCoxeterSystem n).BruhatLE
      (symmSubgroupEquivPermFin n ⟨w, hw⟩) (symmSubgroupEquivPermFin n ⟨σ, hσ⟩)) :
    evalPermSingleHom R (σ : Equiv.Perm ℕ) (doubleGrothendieck R w) = 0 := by
  cases n with
  | zero =>
    exact absurd (Subsingleton.elim (symmSubgroupEquivPermFin 0 ⟨w, hw⟩)
      (symmSubgroupEquivPermFin 0 ⟨σ, hσ⟩) ▸ (TauCeti.permCoxeterSystem 0).bruhatLE_refl _) hnot
  | succ m =>
    suffices h : ∀ (d : ℕ) (u τ : SymmInf) (hu : u ∈ symmSubgroup (m + 1))
        (hτ : τ ∈ symmSubgroup (m + 1)),
        (m + 1).choose 2 - coxeterLength u = d →
        ¬ (TauCeti.permCoxeterSystem (m + 1)).BruhatLE
          (symmSubgroupEquivPermFin (m + 1) ⟨u, hu⟩)
          (symmSubgroupEquivPermFin (m + 1) ⟨τ, hτ⟩) →
        evalPermSingleHom R (τ : Equiv.Perm ℕ) (doubleGrothendieck R u) = 0 from
      h _ w σ hw hσ rfl hnot
    intro d
    induction d with
    | zero =>
      intro u τ hu hτ hd hnot'
      have hadd := coxeterLength_inv_mul_longestPerm_add hu
      have hu_eq : u = longestPerm m := by
        have h1 := coxeterLength_eq_zero_iff.mp
          (by omega : coxeterLength (u⁻¹ * longestPerm m) = 0)
        simpa [mul_assoc] using (congrArg (u * ·) h1).symm
      subst hu_eq
      have hrev : symmSubgroupEquivPermFin (m + 1) ⟨longestPerm m, hu⟩ = Fin.revPerm :=
        ofPermFin_injective (m + 1) (by simp [longestPerm_def])
      have hτ_ne : symmSubgroupEquivPermFin (m + 1) ⟨τ, hτ⟩ ≠ Fin.revPerm := fun heq ↦
        hnot' (by rw [hrev, heq])
      obtain ⟨i, hi⟩ := exists_add_apply_lt_of_ne_revPerm hτ_ne
      rw [doubleGrothendieck_longestPerm, topDoubleGrothendieck_def, map_prod]
      refine Finset.prod_eq_zero (i := (i.val, (τ : Equiv.Perm ℕ) i.val)) ?_ ?_
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        change i.val + (τ : Equiv.Perm ℕ) i.val < m at hi; omega
      · rw [evalPermSingleHom_xSubTSingle, tSubTSingle_self]
    | succ d ih =>
      intro u τ hu hτ hd hnot'
      have hne : longestPerm m * u ≠ 1 := fun h1 ↦ by
        have hinv : u⁻¹ * longestPerm m = 1 := by simpa [mul_inv_rev] using congrArg Inv.inv h1
        have hadd := coxeterLength_inv_mul_longestPerm_add hu
        rw [hinv, coxeterLength_one, zero_add] at hadd; omega
      obtain ⟨r, hrm, hr⟩ := exists_rightDescent_lt_of_ne_longestPerm hu hne
      set v := u * simpleReflection r
      have hsr : simpleReflection r ∈ symmSubgroup (m + 1) :=
        (simpleReflection_mem_symmSubgroup_iff r (m + 1)).mpr (by omega)
      have hv : v ∈ symmSubgroup (m + 1) := mul_mem hu hsr
      have hτr : τ * simpleReflection r ∈ symmSubgroup (m + 1) := mul_mem hτ hsr
      have hstep := coxeterLength_mul_simpleReflection_add_one_of_gt
        (coxeterLength_mul_simpleReflection_lt_iff.mp hr)
      have hvinv : coxeterLength (v⁻¹ * longestPerm m) =
          coxeterLength (longestPerm m * u * simpleReflection r) := by
        rw [← coxeterLength_inv (v⁻¹ * longestPerm m), mul_inv_rev, longestPerm_inv, inv_inv,
          mul_assoc]
      have hlu_len : coxeterLength (longestPerm m * u) = coxeterLength (u⁻¹ * longestPerm m) := by
        rw [← coxeterLength_inv (u⁻¹ * longestPerm m), mul_inv_rev, longestPerm_inv, inv_inv]
      have hadd_u := coxeterLength_inv_mul_longestPerm_add hu
      have hadd_v := coxeterLength_inv_mul_longestPerm_add hv
      have hlen_v : coxeterLength v = coxeterLength u + 1 := by omega
      set cs := TauCeti.permCoxeterSystem (m + 1)
      let sr : Fin ((m + 1) - 1) := ⟨r, by omega⟩
      have hsr_eq : symmSubgroupEquivPermFin (m + 1) ⟨simpleReflection r, hsr⟩ = cs.simple sr :=
        ofPermFin_injective (m + 1) (by rw [ofPermFin_symmSubgroupEquivPermFin, ofPermFin_simple])
      set u' := symmSubgroupEquivPermFin (m + 1) ⟨u, hu⟩
      set v' := symmSubgroupEquivPermFin (m + 1) ⟨v, hv⟩
      set τ' := symmSubgroupEquivPermFin (m + 1) ⟨τ, hτ⟩
      have hv'_eq : v' = u' * cs.simple sr := by rw [← hsr_eq, ← map_mul]; rfl
      have hτr'_eq : symmSubgroupEquivPermFin (m + 1) ⟨τ * simpleReflection r, hτr⟩ =
          τ' * cs.simple sr := by rw [← hsr_eq, ← map_mul]; rfl
      have hlen_u'v' : cs.length u' < cs.length (u' * cs.simple sr) := by
        rw [← hv'_eq, ← coxeterLength_eq_permCoxeterSystem_length hu,
          ← coxeterLength_eq_permCoxeterSystem_length hv]; omega
      have huv_le : cs.BruhatLE u' v' := by
        rw [hv'_eq]; exact (cs.bruhatStep_mul_simple sr hlen_u'v').bruhatLE
      have hnot_desc : ¬ cs.IsRightDescent u' sr := by rw [CoxeterSystem.isRightDescent_iff]; omega
      have hnot_vτ : ¬ cs.BruhatLE v' τ' := fun hle ↦ hnot' (huv_le.trans hle)
      have hnot_vτr : ¬ cs.BruhatLE v' (τ' * cs.simple sr) := fun hle ↦ by
        have := (huv_le.trans hle).bruhatLE_mul_simple hnot_desc
        rw [mul_assoc, cs.simple_mul_simple_self, mul_one] at this; exact hnot' this
      have hev1 : evalPermSingleHom R (τ : Equiv.Perm ℕ) (doubleGrothendieck R v) = 0 :=
        ih v τ hv hτ (by omega) hnot_vτ
      have hev2 : evalPermSingleHom R ((τ * simpleReflection r : SymmInf) : Equiv.Perm ℕ)
          (doubleGrothendieck R v) = 0 :=
        ih v (τ * simpleReflection r) hv hτr (by omega) (by rwa [hτr'_eq])
      have hvu : v * simpleReflection r = u := by simp [v, mul_assoc]
      have hu_pi : doubleGrothendieck R u =
          betaDemazure (DoubleGrothSingleCoeff R) (betaSingle R) r (doubleGrothendieck R v) := by
        rw [betaDemazure_doubleGrothendieck_of_lt (by rw [hvu]; omega), hvu]
      have hmul := congrArg (evalPermSingleHom R (τ : Equiv.Perm ℕ))
        (mul_betaDemazure (betaSingle R) r (doubleGrothendieck R v))
      rw [← hu_pi, map_mul, map_sub, map_sub, map_mul, map_mul,
        permAlgHom_def, evalPermSingleHom_rename, ← Subgroup.coe_mul, hev1, hev2,
        mul_zero, mul_zero, sub_self, evalPermSingleHom_def, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X] at hmul
      exact (isRegular_tSingle_sub ((τ : Equiv.Perm ℕ).injective.ne
        (Nat.ne_of_lt (Nat.lt_succ_self r)))).left
        (by dsimp only; rw [mul_zero]; exact hmul)

/-- **Diagonal vanishing**: specializing $x_i \mapsto t_i$ sends $\mathfrak{G}_w(x; t)$ to
$\delta_{w, 1}$. -/
theorem evalDiagSingleHom_doubleGrothendieck (w : SymmInf) [Decidable (w = 1)] :
    evalDiagSingleHom R (doubleGrothendieck R w) = if w = 1 then 1 else 0 := by
  by_cases hw1 : w = 1
  · subst hw1; simp
  · rw [ite_eq_right hw1, ← evalPermSingleHom_one]
    obtain ⟨n, hw⟩ := exists_mem_symmSubgroup w
    have hone : (1 : SymmInf) ∈ symmSubgroup n := one_mem (symmSubgroup n)
    have hcoe : ((1 : SymmInf) : Equiv.Perm ℕ) = 1 := rfl
    rw [← hcoe]
    refine evalPermSingleHom_doubleGrothendieck_eq_zero hw hone fun hle ↦ ?_
    have h1 : symmSubgroupEquivPermFin n ⟨1, hone⟩ = 1 := map_one _
    rw [h1, (TauCeti.permCoxeterSystem n).bruhatLE_one_iff] at hle
    have := ofPermFin_symmSubgroupEquivPermFin n ⟨w, hw⟩
    rw [hle, map_one] at this; exact hw1 this.symm

/-- Diagonal vanishing in $\mathcal{B}_R[x]$:
$\mathrm{diag}_t(\iota_t(\mathfrak{G}_w(x; t))) = \delta_{w, 1}$. -/
theorem evalDiagPolyHom_inlSinglePolyHom_doubleGrothendieck (w : SymmInf) [Decidable (w = 1)] :
    evalDiagPolyHom R (inlSinglePolyHom R (doubleGrothendieck R w)) = if w = 1 then 1 else 0 := by
  rw [evalDiagPolyHom_inlSinglePolyHom, evalDiagSingleHom_doubleGrothendieck]
  split_ifs <;> simp

private lemma evalDiagSingleHom_prod_shiftedBetaDemazure_doubleGrothendieck (L : List ℕ) :
    ∀ (w : SymmInf) [Decidable (wordProd L = w)],
      L.length ≤ coxeterLength w →
      evalDiagSingleHom R
        (((L.map (shiftedBetaDemazure (DoubleGrothSingleCoeff R) (betaSingle R))).prod)
          (doubleGrothendieck R w)) =
        if wordProd L = w then 1 else 0 := by
  induction L using List.reverseRecOn with
  | nil =>
    intro w _ _
    simp only [List.map_nil, List.prod_nil, one_apply_eq_self]
    classical
    rw [evalDiagSingleHom_doubleGrothendieck]
    by_cases hw : w = 1
    · subst hw; rw [ite_eq_left rfl, ite_eq_left wordProd_nil]
    · rw [ite_eq_right hw, ite_eq_right (fun h ↦ hw (wordProd_nil.symm.trans h).symm)]
  | append_singleton M i ih =>
    intro w _ hlen
    rw [List.length_append, List.length_singleton] at hlen
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      mul_apply_eq_comp, shiftedBetaDemazure_doubleGrothendieck]
    by_cases hlt : coxeterLength (w * simpleReflection i) < coxeterLength w
    · rw [ite_eq_left hlt, map_add, map_smul, map_add, AlgHom.map_smul_of_tower, smul_eq_mul]
      have hadd := coxeterLength_mul_simpleReflection_add_one_of_gt
        (coxeterLength_mul_simpleReflection_lt_iff.mp hlt)
      classical
      rw [ih (w * simpleReflection i) (by omega), ih w (by omega)]
      have hne : wordProd M ≠ w := fun heq ↦ by
        have := coxeterLength_wordProd_le M; rw [heq] at this; omega
      rw [ite_eq_right hne, mul_zero, add_zero]
      have hiff : wordProd M = w * simpleReflection i ↔ wordProd (M ++ [i]) = w := by
        rw [wordProd_append, wordProd_singleton]
        exact ⟨fun h ↦ by rw [h, mul_assoc, simpleReflection_mul_self, mul_one],
          fun h ↦ by rw [← h, mul_assoc, simpleReflection_mul_self, mul_one]⟩
      by_cases hm : wordProd M = w * simpleReflection i
      · rw [ite_eq_left hm, ite_eq_left (hiff.mp hm)]
      · rw [ite_eq_right hm, ite_eq_right (mt hiff.mpr hm)]
    · rw [ite_eq_right hlt, map_zero, map_zero]
      have hne : wordProd (M ++ [i]) ≠ w := fun heq ↦ by
        rw [wordProd_append, wordProd_singleton] at heq
        have hwsi : w * simpleReflection i = wordProd M := by
          rw [← heq, mul_assoc, simpleReflection_mul_self, mul_one]
        have := coxeterLength_wordProd_le M; rw [← hwsi] at this; exact hlt (by omega)
      rw [ite_eq_right hne]

/-- **Unitriangularity** over $\mathcal{A}_R$: for $\ell(u) \le \ell(w)$,
$\mathrm{diag}_t(\widehat{\pi}_u(\mathfrak{G}_w(x; t))) = \delta_{u, w}$. -/
theorem evalDiagSingleHom_shiftedBetaDemazurePerm_doubleGrothendieck {u w : SymmInf}
    (h : coxeterLength u ≤ coxeterLength w) [Decidable (u = w)] :
    evalDiagSingleHom R
        (shiftedBetaDemazurePerm (DoubleGrothSingleCoeff R) (betaSingle R) u
          (doubleGrothendieck R w)) =
      if u = w then 1 else 0 := by
  classical
  obtain ⟨L, hprod, hlen⟩ := exists_reduced_word u
  rw [shiftedBetaDemazurePerm_eq_prod_of_reduced _ hprod hlen]
  have hres := evalDiagSingleHom_prod_shiftedBetaDemazure_doubleGrothendieck (R := R) L w (by omega)
  rw [hres, hprod]; split_ifs <;> rfl

/-- **Unitriangularity** over $\mathcal{B}_R$: for $\ell(u) \le \ell(w)$,
$\mathrm{diag}_t(\widehat{\pi}_u(\iota_t(\mathfrak{G}_w(x; t)))) = \delta_{u, w}$. -/
theorem evalDiagPolyHom_shiftedBetaDemazurePerm_inlSinglePolyHom_doubleGrothendieck
    {u w : SymmInf} (h : coxeterLength u ≤ coxeterLength w) [Decidable (u = w)] :
    evalDiagPolyHom R
        (shiftedBetaDemazurePerm (DoubleGrothCoeff R) (betaCoeff R) u
          (inlSinglePolyHom R (doubleGrothendieck R w))) =
      if u = w then 1 else 0 := by
  rw [inlSinglePolyHom_def, ← inlSingleHom_betaSingle (R := R), ← map_shiftedBetaDemazurePerm,
    ← inlSinglePolyHom_def, evalDiagPolyHom_inlSinglePolyHom,
    evalDiagSingleHom_shiftedBetaDemazurePerm_doubleGrothendieck h]
  split_ifs <;> simp

end BruhatVanishingAndUnitriangularity

/-! ### Staircase submodules and free module basis theorem -/

section StaircaseAndBasis

variable {R : Type*} [CommRing R]

variable (R) in
/-- The $N$-th staircase $\mathcal{A}_R$-submodule $\mathcal{M}_N \subseteq \mathcal{A}_R[x]$ of
polynomials supported on $\{x_0, \dots, x_{N-1}\}$ with $\deg_{x_i}(F) < N - i$ for all
$0 \le i < N$. -/
@[expose] noncomputable def staircaseSubmodule (N : ℕ) :
    Submodule (DoubleGrothSingleCoeff R) (DoubleGrothSinglePoly R) where
  carrier := {F | F.vars ⊆ Finset.range N ∧ ∀ i < N, F.degreeOf i < N - i}
  zero_mem' := ⟨by simp, fun i hi ↦ by simp; omega⟩
  add_mem' {p q} hp hq :=
    ⟨(MvPolynomial.vars_add_subset p q).trans (Finset.union_subset hp.1 hq.1),
      fun i hi ↦ lt_of_le_of_lt (MvPolynomial.degreeOf_add_le i p q)
        (max_lt (hp.2 i hi) (hq.2 i hi))⟩
  smul_mem' c {p} hp := by
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [MvPolynomial.smul_eq_C_mul]
      exact (MvPolynomial.vars_mul (MvPolynomial.C c) p).trans (by simpa using hp.1)
    · rw [MvPolynomial.smul_eq_C_mul]
      exact lt_of_le_of_lt (MvPolynomial.degreeOf_C_mul_le p i c) (hp.2 i hi)

@[grind =] theorem mem_staircaseSubmodule_iff {N : ℕ} {F : DoubleGrothSinglePoly R} :
    F ∈ staircaseSubmodule R N ↔ F.vars ⊆ Finset.range N ∧ ∀ i < N, F.degreeOf i < N - i :=
  Iff.rfl

private lemma xSubTSingle_eq_mul_C (a b : ℕ) :
    xSubTSingle R a b =
      (MvPolynomial.X a - MvPolynomial.C (tSingle R b)) *
        MvPolynomial.C (((isUnit_one_add_beta_mul_tSingle R b).unit⁻¹ :
          (DoubleGrothSingleCoeff R)ˣ) : DoubleGrothSingleCoeff R) := by
  symm; rw [xSubTSingle_def, eq_fglSub_iff]
  let u : DoubleGrothSingleCoeff R :=
    ((isUnit_one_add_beta_mul_tSingle R b).unit⁻¹ : (DoubleGrothSingleCoeff R)ˣ)
  have hu : u * (1 + betaSingle R * tSingle R b) = 1 :=
    (isUnit_one_add_beta_mul_tSingle R b).val_inv_mul
  calc (MvPolynomial.X a - MvPolynomial.C (tSingle R b)) * MvPolynomial.C u *
          (1 + betaSinglePoly R * tSinglePoly R b)
      = (MvPolynomial.X a - MvPolynomial.C (tSingle R b)) *
          MvPolynomial.C (u * (1 + betaSingle R * tSingle R b)) := by
        rw [betaSinglePoly_def, tSinglePoly_def, mul_assoc, map_mul, map_add, map_one, map_mul]
    _ = xSinglePoly R a - tSinglePoly R b := by
        rw [hu, map_one, mul_one, xSinglePoly_def, tSinglePoly_def]

private lemma vars_X_subset_singleton {S : Type*} [CommRing S] (a : ℕ) :
    (MvPolynomial.X a : MvPolynomial ℕ S).vars ⊆ {a} := by
  rcases subsingleton_or_nontrivial S with _ | _
  · rw [Subsingleton.elim (MvPolynomial.X a : MvPolynomial ℕ S) 0, MvPolynomial.vars_0]
    exact Finset.empty_subset _
  · rw [MvPolynomial.vars_X]

private lemma degreeOf_X_le_ite {S : Type*} [CommRing S] (a i : ℕ) :
    (MvPolynomial.X a : MvPolynomial ℕ S).degreeOf i ≤ if i = a then 1 else 0 := by
  by_cases hia : i = a
  · subst hia; rw [ite_eq_left rfl]
    rcases subsingleton_or_nontrivial S with _ | _
    · rw [Subsingleton.elim (MvPolynomial.X i : MvPolynomial ℕ S) 0, MvPolynomial.degreeOf_zero]
      exact Nat.zero_le 1
    · rw [MvPolynomial.degreeOf_X_self]
  · rw [ite_eq_right hia, MvPolynomial.degreeOf_X_of_ne hia]

private lemma vars_xSubTSingle_subset (a b : ℕ) : (xSubTSingle R a b).vars ⊆ {a} := by
  rw [xSubTSingle_eq_mul_C]
  refine (MvPolynomial.vars_mul _ _).trans ?_
  rw [MvPolynomial.vars_C, Finset.union_empty]
  refine (MvPolynomial.vars_sub_subset (p := MvPolynomial.X a)
    (q := MvPolynomial.C (tSingle R b))).trans ?_
  rw [MvPolynomial.vars_C, Finset.union_empty]
  exact vars_X_subset_singleton a

private lemma degreeOf_xSubTSingle_le (a b i : ℕ) :
    (xSubTSingle R a b).degreeOf i ≤ if i = a then 1 else 0 := by
  rw [xSubTSingle_eq_mul_C, mul_comm]
  refine (MvPolynomial.degreeOf_C_mul_le _ i _).trans ?_
  refine (MvPolynomial.degreeOf_sub_le i _ _).trans ?_
  rw [MvPolynomial.degreeOf_C, max_eq_left (Nat.zero_le _)]
  exact degreeOf_X_le_ite a i

private lemma vars_prod_subset {S : Type*} [CommRing S] {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial ℕ S) : (∏ p ∈ s, f p).vars ⊆ s.biUnion (fun p ↦ (f p).vars) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.biUnion_insert]
    exact (MvPolynomial.vars_mul _ _).trans (Finset.union_subset_union_right ih)

private lemma degreeOf_prod_le {S : Type*} [CommRing S] {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial ℕ S) (i : ℕ) :
    (∏ p ∈ s, f p).degreeOf i ≤ ∑ p ∈ s, (f p).degreeOf i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.degreeOf_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add_left ih _)

private lemma vars_sum_subset {S : Type*} [CommRing S] {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial ℕ S) {N : ℕ} (hf : ∀ a ∈ s, (f a).vars ⊆ Finset.range N) :
    (∑ a ∈ s, f a).vars ⊆ Finset.range N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.vars_add_subset _ _).trans
      (Finset.union_subset (hf a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)))

private lemma degreeOf_sum_lt {S : Type*} [CommRing S] {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial ℕ S) {i M : ℕ} (hM : 0 < M)
    (hf : ∀ a ∈ s, (f a).degreeOf i < M) : (∑ a ∈ s, f a).degreeOf i < M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (MvPolynomial.degreeOf_add_le i _ _)
      (max_lt (hf a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)))

private lemma degreeOf_map_le {S₁ S₂ : Type*} [CommRing S₁] [CommRing S₂]
    (φ : S₁ →+* S₂) (P : MvPolynomial ℕ S₁) (i : ℕ) :
    (MvPolynomial.map φ P).degreeOf i ≤ P.degreeOf i := by
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ Finset.le_sup (f := fun x : ℕ →₀ ℕ ↦ x i) ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hm
  exact MvPolynomial.mem_support_iff.mpr fun h0 ↦ hm (by rw [h0, map_zero])

/-- The top double Grothendieck polynomial $\Gamma_n(x; t)$ lies in `staircaseSubmodule R (n + 1)`.
-/
theorem topDoubleGrothendieck_mem_staircaseSubmodule (n : ℕ) :
    topDoubleGrothendieck R n ∈ staircaseSubmodule R (n + 1) := by
  rw [mem_staircaseSubmodule_iff, topDoubleGrothendieck_def]
  set T : Finset (ℕ × ℕ) :=
    (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 + p.2 < n)
  refine ⟨(vars_prod_subset T _).trans (Finset.biUnion_subset.mpr fun p hp ↦
    (vars_xSubTSingle_subset p.1 p.2).trans (Finset.singleton_subset_iff.mpr
      (Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hp).2; omega)))), fun i hi ↦ ?_⟩
  refine lt_of_le_of_lt ((degreeOf_prod_le T _ i).trans
    (Finset.sum_le_sum fun p _ ↦ degreeOf_xSubTSingle_le p.1 p.2 i)) ?_
  rw [← Finset.card_filter]
  have hcard : (T.filter fun p ↦ i = p.1).card ≤ (Finset.range (n - i)).card := by
    refine Finset.card_le_card_of_injOn Prod.snd (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    · obtain ⟨hpT, rfl⟩ := Finset.mem_filter.mp hp
      have hlt := (Finset.mem_filter.mp hpT).2; exact Finset.mem_range.mpr (by omega)
    · exact Prod.ext ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2) h
  rw [Finset.card_range] at hcard; omega

/-- Every $\mathfrak{G}_w(x; t)$ with $w \in S_N$ lies in the $N$-th staircase submodule
$\mathcal{M}_N$. -/
theorem doubleGrothendieck_mem_staircaseSubmodule {N : ℕ} {w : SymmInf}
    (hw : w ∈ symmSubgroup N) : doubleGrothendieck R w ∈ staircaseSubmodule R N := by
  cases N with
  | zero =>
    have hw1 : w = 1 := Subtype.ext <| Equiv.ext fun i ↦ hw i (Nat.zero_le i)
    subst hw1; rw [doubleGrothendieck_one, mem_staircaseSubmodule_iff]
    exact ⟨by simp, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | succ n =>
    rw [doubleGrothendieck_eq_of_mem_symmSubgroup hw, mem_staircaseSubmodule_iff]
    have htop := mem_staircaseSubmodule_iff.mp (topDoubleGrothendieck_mem_staircaseSubmodule
      (R := R) n)
    have hmem : w⁻¹ * longestPerm n ∈ symmSubgroup (n + 1) :=
      mul_mem (inv_mem hw) (longestPerm_mem_symmSubgroup n)
    exact ⟨vars_betaDemazurePerm_subset_range _ hmem htop.1 htop.2,
      degreeOf_betaDemazurePerm_lt _ hmem htop.1 htop.2⟩

private lemma linearIndependent_of_unitriangular {S : Type*} [CommRing S] {β : S}
    (ev : MvPolynomial ℕ S →ₐ[S] S) (G : SymmInf → MvPolynomial ℕ S)
    (hdiag : ∀ {u w : SymmInf} [Decidable (u = w)], coxeterLength u ≤ coxeterLength w →
      ev (shiftedBetaDemazurePerm S β u (G w)) = if u = w then 1 else 0) :
    LinearIndependent S G := by
  classical
  rw [linearIndependent_iff']; intro s g hg; by_contra hnot; push Not at hnot
  set s' := s.filter fun w ↦ g w ≠ 0
  have hs'_ne : s'.Nonempty := by
    obtain ⟨w, hw, hgw⟩ := hnot; exact ⟨w, Finset.mem_filter.mpr ⟨hw, hgw⟩⟩
  obtain ⟨u, hu_mem, hu_min⟩ := Finset.exists_min_image s' coxeterLength hs'_ne
  obtain ⟨hu_s, hgu_ne⟩ := Finset.mem_filter.mp hu_mem
  have hev := congrArg (fun P ↦ ev (shiftedBetaDemazurePerm S β u P)) hg
  rw [map_zero, map_zero, map_sum, map_sum] at hev
  have hsum : ∑ w ∈ s, ev (shiftedBetaDemazurePerm S β u (g w • G w)) = g u := by
    rw [Finset.sum_eq_single u]
    · rw [LinearMap.map_smul, AlgHom.map_smul_of_tower, smul_eq_mul, hdiag le_rfl,
        ite_eq_left rfl, mul_one]
    · intro w hw hwu
      rw [LinearMap.map_smul, AlgHom.map_smul_of_tower, smul_eq_mul]
      by_cases hgw : g w = 0
      · rw [hgw, zero_mul]
      · have hle : coxeterLength u ≤ coxeterLength w :=
          hu_min w (Finset.mem_filter.mpr ⟨hw, hgw⟩)
        rw [hdiag hle, ite_eq_right hwu.symm, mul_zero]
    · intro h; exact absurd hu_s h
  rw [hsum] at hev; exact hgu_ne hev

private lemma coxeterLength_le_choose_two {N : ℕ} {u : SymmInf} (hu : u ∈ symmSubgroup N) :
    coxeterLength u ≤ N.choose 2 := by
  cases N with
  | zero =>
    have hu1 : u = 1 := Subtype.ext <| Equiv.ext fun i ↦ hu i (Nat.zero_le i)
    subst hu1; simp
  | succ n => have := coxeterLength_inv_mul_longestPerm_add hu; omega

private lemma mem_span_of_staircase {S : Type*} [CommRing S] {β : S}
    (ev : MvPolynomial ℕ S →ₐ[S] S)
    (hunit : ∀ i : ℕ, IsUnit (ev (1 + MvPolynomial.C β * MvPolynomial.X i)))
    (G : SymmInf → MvPolynomial ℕ S)
    (hmem : ∀ {N : ℕ} {w : SymmInf}, w ∈ symmSubgroup N →
      (G w).vars ⊆ Finset.range N ∧ ∀ i < N, (G w).degreeOf i < N - i)
    (hdiag : ∀ {u w : SymmInf} [Decidable (u = w)], coxeterLength u ≤ coxeterLength w →
      ev (shiftedBetaDemazurePerm S β u (G w)) = if u = w then 1 else 0)
    {N : ℕ} {F : MvPolynomial ℕ S}
    (hvars : F.vars ⊆ Finset.range N) (hdeg : ∀ i < N, F.degreeOf i < N - i) :
    F ∈ Submodule.span S (Set.range fun w : symmSubgroup N ↦ G w.1) := by
  classical
  have hsub_step : ∀ k : ℕ, ∃ D : MvPolynomial ℕ S,
      F - D ∈ Submodule.span S (Set.range fun w : symmSubgroup N ↦ G w.1) ∧
      D.vars ⊆ Finset.range N ∧ (∀ i < N, D.degreeOf i < N - i) ∧
      ∀ u ∈ symmSubgroup N, coxeterLength u < k →
        ev (shiftedBetaDemazurePerm S β u D) = 0 := by
    intro k
    induction k with
    | zero =>
      exact ⟨F, by rw [sub_self]; exact Submodule.zero_mem _, hvars, hdeg,
        fun _ _ hlt ↦ absurd hlt (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨D, hFD, hvD, hdD, hvan⟩ := ih
      set S_k : Finset (symmSubgroup N) :=
        Finset.univ.filter fun w : symmSubgroup N ↦ coxeterLength w.1 = k
      set C_k : MvPolynomial ℕ S := ∑ w ∈ S_k, ev (shiftedBetaDemazurePerm S β w.1 D) • G w.1
      have hCk_span : C_k ∈ Submodule.span S (Set.range fun w : symmSubgroup N ↦ G w.1) :=
        Submodule.sum_mem _ fun w _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)
      have hCk_vars : C_k.vars ⊆ Finset.range N := vars_sum_subset S_k _ fun a _ ↦ by
        rw [MvPolynomial.smul_eq_C_mul]
        exact (MvPolynomial.vars_mul _ _).trans (by simpa using (hmem a.2).1)
      have hCk_deg : ∀ i < N, C_k.degreeOf i < N - i := fun i hi ↦
        degreeOf_sum_lt S_k _ (by omega) fun a _ ↦ by
          rw [MvPolynomial.smul_eq_C_mul]
          exact lt_of_le_of_lt (MvPolynomial.degreeOf_C_mul_le _ i _) ((hmem a.2).2 i hi)
      refine ⟨D - C_k, ?_, ?_, ?_, fun u hu hlt ↦ ?_⟩
      · rw [sub_sub_eq_add_sub, add_sub_right_comm]; exact Submodule.add_mem _ hFD hCk_span
      · exact (MvPolynomial.vars_sub_subset (p := D) (q := C_k)).trans
          (Finset.union_subset hvD hCk_vars)
      · intro i hi
        exact lt_of_le_of_lt (MvPolynomial.degreeOf_sub_le i D C_k)
          (max_lt (hdD i hi) (hCk_deg i hi))
      · rw [map_sub, map_sub, map_sum, map_sum]
        have hsum_eq : ∑ w ∈ S_k,
            ev (shiftedBetaDemazurePerm S β u (ev (shiftedBetaDemazurePerm S β w.1 D) • G w.1)) =
            if coxeterLength u = k then ev (shiftedBetaDemazurePerm S β u D) else 0 := by
          have hterm : ∀ w ∈ S_k,
              ev (shiftedBetaDemazurePerm S β u
                  (ev (shiftedBetaDemazurePerm S β w.1 D) • G w.1)) =
                if u = w.1 then ev (shiftedBetaDemazurePerm S β w.1 D) else 0 := fun w hw ↦ by
            have hwk : coxeterLength w.1 = k := (Finset.mem_filter.mp hw).2
            rw [LinearMap.map_smul, AlgHom.map_smul_of_tower, smul_eq_mul,
              hdiag (by omega : coxeterLength u ≤ coxeterLength w.1)]
            split_ifs <;> simp
          rw [Finset.sum_congr rfl hterm]
          by_cases huk : coxeterLength u = k
          · have hu_mem : (⟨u, hu⟩ : symmSubgroup N) ∈ S_k :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, huk⟩
            rw [ite_eq_left huk, Finset.sum_eq_single ⟨u, hu⟩]
            · simp
            · intro w _ hne; exact ite_eq_right fun h ↦ hne (Subtype.ext h.symm)
            · intro hnot; exact absurd hu_mem hnot
          · rw [ite_eq_right huk]
            refine Finset.sum_eq_zero fun w hw ↦ ite_eq_right fun h ↦ ?_
            exact huk (h ▸ (Finset.mem_filter.mp hw).2)
        rw [hsum_eq]
        by_cases huk : coxeterLength u = k
        · rw [ite_eq_left huk, sub_self]
        · rw [ite_eq_right huk, sub_zero, hvan u hu (by omega)]
  obtain ⟨D, hFD, hvD, hdD, hvan⟩ := hsub_step (N.choose 2 + 1)
  have hD0 : D = 0 := eq_zero_of_forall_ev_shiftedBetaDemazurePerm_eq_zero ev hunit fun u ↦ by
    by_cases hu : u ∈ symmSubgroup N
    · exact hvan u hu (Nat.lt_succ_of_le (coxeterLength_le_choose_two hu))
    · rw [shiftedBetaDemazurePerm_eq_zero_of_not_mem_symmSubgroup β hu hvD hdD, map_zero]
  rwa [hD0, sub_zero] at hFD

private lemma exists_staircase_bound {S : Type*} [CommRing S] (F : MvPolynomial ℕ S) :
    ∃ N : ℕ, F.vars ⊆ Finset.range N ∧ ∀ i < N, F.degreeOf i < N - i := by
  refine ⟨F.vars.sup id + F.totalDegree + 2, fun x hx ↦ ?_, fun i hi ↦ ?_⟩
  · have := Finset.le_sup (f := id) hx
    exact Finset.mem_range.mpr (by dsimp only [id] at this; omega)
  · by_cases him : i ∈ F.vars
    · have h1 := Finset.le_sup (f := id) him
      have h2 := MvPolynomial.degreeOf_le_totalDegree F i
      dsimp only [id] at h1; omega
    · have h0 : F.degreeOf i = 0 := by
        by_contra hne; exact him (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hne)
      omega

/-- Every polynomial in the $N$-th staircase submodule $\mathcal{M}_N$ is an $\mathcal{A}_R$-linear
combination of $\{\mathfrak{G}_w(x; t) \mid w \in S_N\}$. -/
theorem staircaseSubmodule_eq_span_doubleGrothendieck (N : ℕ) :
    staircaseSubmodule R N =
      Submodule.span (DoubleGrothSingleCoeff R)
        (Set.range fun w : symmSubgroup N ↦ doubleGrothendieck R w.1) := by
  refine le_antisymm (fun F hF ↦ ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨hv, hd⟩ := mem_staircaseSubmodule_iff.mp hF
    exact mem_span_of_staircase (evalDiagSingleHom R)
      (fun i ↦ by simpa [evalDiagSingleHom_def] using isUnit_one_add_beta_mul_tSingle R i)
      (doubleGrothendieck R)
      (fun hw ↦ mem_staircaseSubmodule_iff.mp (doubleGrothendieck_mem_staircaseSubmodule hw))
      (fun h ↦ evalDiagSingleHom_shiftedBetaDemazurePerm_doubleGrothendieck h) hv hd
  · rintro _ ⟨w, rfl⟩; exact doubleGrothendieck_mem_staircaseSubmodule w.2

/-- The double Grothendieck polynomials $\{\mathfrak{G}_w(x; t) \mid w \in S_\infty\}$ are
$\mathcal{A}_R$-linearly independent in $\mathcal{A}_R[x]$. -/
theorem doubleGrothendieck_linearIndependent :
    LinearIndependent (DoubleGrothSingleCoeff R) (doubleGrothendieck R) :=
  linearIndependent_of_unitriangular (evalDiagSingleHom R) (doubleGrothendieck R)
    (fun h ↦ evalDiagSingleHom_shiftedBetaDemazurePerm_doubleGrothendieck h)

variable (R) in
/-- Free $\mathcal{A}_R$-module basis $\{\mathfrak{G}_w(x; t) \mid w \in S_N\}$ of the $N$-th
staircase submodule $\mathcal{M}_N$. -/
@[expose] noncomputable def staircaseBasis (N : ℕ) :
    Module.Basis (symmSubgroup N) (DoubleGrothSingleCoeff R) (staircaseSubmodule R N) :=
  Module.Basis.mk
    (v := fun w : symmSubgroup N ↦
      ⟨doubleGrothendieck R w.1, doubleGrothendieck_mem_staircaseSubmodule w.2⟩)
    ((doubleGrothendieck_linearIndependent (R := R)).comp Subtype.val Subtype.val_injective
      |>.of_comp (staircaseSubmodule R N).subtype)
    (by
      intro ⟨F, hF⟩ _
      have hspan := staircaseSubmodule_eq_span_doubleGrothendieck (R := R) N
      rw [hspan] at hF
      refine Submodule.span_induction (p := fun x hx ↦
          (⟨x, hspan.symm ▸ hx⟩ : staircaseSubmodule R N) ∈
            Submodule.span (DoubleGrothSingleCoeff R)
              (Set.range fun w : symmSubgroup N ↦
                (⟨doubleGrothendieck R w.1,
                  doubleGrothendieck_mem_staircaseSubmodule w.2⟩ : staircaseSubmodule R N)))
        ?_ (by exact Submodule.zero_mem _)
        (fun x y hx hy ihx ihy ↦ Submodule.add_mem _ ihx ihy)
        (fun c x hx ihx ↦ Submodule.smul_mem _ c ihx) hF
      rintro _ ⟨w, rfl⟩; exact Submodule.subset_span ⟨w, rfl⟩)

@[simp, grind =] theorem staircaseBasis_apply (N : ℕ) (w : symmSubgroup N) :
    (staircaseBasis R N w : DoubleGrothSinglePoly R) = doubleGrothendieck R w.1 := by
  simp [staircaseBasis]

variable (R) in
/-- The free $\mathcal{A}_R$-module basis $\{\mathfrak{G}_w(x; t) \mid w \in S_\infty\}$ of
$\mathcal{A}_R[x]$. -/
@[expose] noncomputable def doubleGrothendieckBasis :
    Module.Basis SymmInf (DoubleGrothSingleCoeff R) (DoubleGrothSinglePoly R) :=
  Module.Basis.mk doubleGrothendieck_linearIndependent fun F _ ↦ by
    obtain ⟨N, hv, hd⟩ := exists_staircase_bound F
    have hmem : F ∈ Submodule.span (DoubleGrothSingleCoeff R)
        (Set.range fun w : symmSubgroup N ↦ doubleGrothendieck R w.1) := by
      rw [← staircaseSubmodule_eq_span_doubleGrothendieck]
      exact mem_staircaseSubmodule_iff.mpr ⟨hv, hd⟩
    exact Submodule.span_mono (by rintro _ ⟨w, rfl⟩; exact ⟨w.1, rfl⟩) hmem

@[simp, grind =] theorem doubleGrothendieckBasis_apply (w : SymmInf) :
    doubleGrothendieckBasis R w = doubleGrothendieck R w := by
  simp [doubleGrothendieckBasis]

/-- The embedded double Grothendieck polynomials
$\{\iota_t(\mathfrak{G}_w(x; t)) \mid w \in S_\infty\}$ are $\mathcal{B}_R$-linearly independent
in $\mathcal{B}_R[x]$. -/
theorem inlSinglePolyHom_doubleGrothendieck_linearIndependent :
    LinearIndependent (DoubleGrothCoeff R)
      (fun w : SymmInf ↦ inlSinglePolyHom R (doubleGrothendieck R w)) :=
  linearIndependent_of_unitriangular (evalDiagPolyHom R)
    (fun w ↦ inlSinglePolyHom R (doubleGrothendieck R w))
    (fun h ↦ evalDiagPolyHom_shiftedBetaDemazurePerm_inlSinglePolyHom_doubleGrothendieck h)

variable (R) in
/-- The free $\mathcal{B}_R$-module basis $\{\iota_t(\mathfrak{G}_w(x; t)) \mid w \in S_\infty\}$
of $\mathcal{B}_R[x]$. -/
@[expose] noncomputable def doubleGrothPolyBasis :
    Module.Basis SymmInf (DoubleGrothCoeff R) (DoubleGrothPoly R) :=
  Module.Basis.mk inlSinglePolyHom_doubleGrothendieck_linearIndependent fun F _ ↦ by
    obtain ⟨N, hv, hd⟩ := exists_staircase_bound F
    have hmem : F ∈ Submodule.span (DoubleGrothCoeff R)
        (Set.range fun w : symmSubgroup N ↦ inlSinglePolyHom R (doubleGrothendieck R w.1)) :=
      mem_span_of_staircase (evalDiagPolyHom R)
        (fun i ↦ by simpa [evalDiagPolyHom_def] using isUnit_one_add_beta_mul_tCoeff R i)
        (fun w ↦ inlSinglePolyHom R (doubleGrothendieck R w))
        (fun hw ↦ by
          obtain ⟨hvG, hdG⟩ := mem_staircaseSubmodule_iff.mp
            (doubleGrothendieck_mem_staircaseSubmodule (R := R) hw)
          rw [inlSinglePolyHom_def]
          exact ⟨(MvPolynomial.vars_map (f := inlSingleHom R)
              (p := doubleGrothendieck R _)).trans hvG,
            fun i hi ↦ lt_of_le_of_lt (degreeOf_map_le _ _ _) (hdG i hi)⟩)
        (fun h ↦ evalDiagPolyHom_shiftedBetaDemazurePerm_inlSinglePolyHom_doubleGrothendieck h)
        hv hd
    exact Submodule.span_mono (by rintro _ ⟨w, rfl⟩; exact ⟨w.1, rfl⟩) hmem

@[simp, grind =] theorem doubleGrothPolyBasis_apply (w : SymmInf) :
    doubleGrothPolyBasis R w = inlSinglePolyHom R (doubleGrothendieck R w) := by
  simp [doubleGrothPolyBasis]

end StaircaseAndBasis

/-! ### Cohomology and multiplicative specializations -/

section Specializations

variable {R : Type*} [CommRing R]

/-- **Cohomology specialization**: setting $\beta = 0$ sends $\mathfrak{G}_w(x; t)$ to the double
Schubert polynomial $\mathfrak{S}_w(x; y)$. -/
theorem betaZeroSinglePolyHom_doubleGrothendieck (w : SymmInf) :
    betaZeroSinglePolyHom R (doubleGrothendieck R w) = doubleSchubert R w := by
  obtain ⟨n, hn⟩ := exists_mem_symmSubgroup w
  have hw : w ∈ symmSubgroup (n + 1) := symmSubgroup_mono (Nat.le_succ n) hn
  rw [doubleGrothendieck_eq_of_mem_symmSubgroup hw, doubleSchubert_eq_of_mem_symmSubgroup hw,
    betaZeroSinglePolyHom_def, map_betaDemazurePerm, betaZeroSingleHom_betaSingle,
    betaDemazurePerm_zero, ← betaZeroSinglePolyHom_def,
    betaZeroSinglePolyHom_topDoubleGrothendieck]

/-- Setting $\beta = 0$ on the single Grothendieck polynomial $\mathfrak{G}_w(x)$ recovers the
single Schubert polynomial $\mathfrak{S}_w(x) = \mathfrak{S}_w(x; 0)$. -/
theorem betaZero_singleGrothendieck (w : SymmInf) :
    MvPolynomial.map (Polynomial.evalRingHom (0 : R)) (singleGrothendieck R w) =
      evalCoeffZero R (doubleSchubert R w) := by
  rw [singleGrothendieck_def, tZeroSinglePolyHom_def, MvPolynomial.map_map,
    ← eval_zero_comp_betaZeroSingleHom, ← MvPolynomial.map_map, ← betaZeroSinglePolyHom_def,
    ← evalCoeffZero_def, betaZeroSinglePolyHom_doubleGrothendieck]

/-- Multiplicative K-theoretic specialization of $\Gamma_n(x; t)$:
$\Gamma_n(x; t) \mapsto \prod_{i + j < n} (1 - X_i T_j^{-1})$. -/
theorem kzjSinglePolyHom_topDoubleGrothendieck {E : Type*} [CommRing E] [Algebra R E]
    (X : ℕ → E) (T : ℕ → Eˣ) (n : ℕ) :
    kzjSinglePolyHom R X T (topDoubleGrothendieck R n) =
      ∏ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 + p.2 < n),
        (1 - X p.1 * ↑(T p.2)⁻¹) := by
  simp [topDoubleGrothendieck_def, map_prod]

/-- Multiplicative K-theoretic intertwining of $\pi_i$ with the operator
$\bar{\partial}_i(f) = (X_{i+1} f - X_i s_i(f))(X_{i+1} - X_i)^{-1}$ in cleared-denominator
form. -/
theorem kzjSinglePolyHom_betaDemazure {E : Type*} [CommRing E] [Algebra R E]
    (X : ℕ → E) (T : ℕ → Eˣ) (i : ℕ) (f : DoubleGrothSinglePoly R) :
    (X (i + 1) - X i) *
        kzjSinglePolyHom R X T
          (betaDemazure (DoubleGrothSingleCoeff R) (betaSingle R) i f) =
      X (i + 1) * kzjSinglePolyHom R X T f -
        X i * kzjSinglePolyHom R X T
          (permAlgHom (DoubleGrothSingleCoeff R) (simpleReflection i) f) := by
  have h := congrArg (kzjSinglePolyHom R X T) (mul_betaDemazure (betaSingle R) i f)
  simp only [map_mul, map_sub, map_add, map_one, kzjSinglePolyHom_C, kzjSingleCoeffHom_betaSingle,
    ← xSinglePoly_def, kzjSinglePolyHom_xSinglePoly] at h
  linear_combination h

end Specializations

/-! ### Non-vacuity and nontriviality witnesses -/

section Witnesses

variable {R : Type*} [CommRing R]

/-- Over any nontrivial commutative ring $R$, $\mathfrak{G}_{s_0}(x; t) \neq 0$. -/
theorem doubleGrothendieck_simpleReflection_zero_ne_zero [Nontrivial R] :
    doubleGrothendieck R (simpleReflection 0) ≠ 0 := by
  intro h
  have hev := congrArg (evalPermSingleHom R (Equiv.swap 0 1)) h
  rw [doubleGrothendieck_simpleReflection_zero, evalPermSingleHom_xSubTSingle,
    Equiv.swap_apply_left, map_zero] at hev
  exact tSubTSingle_ne_zero (R := R) (by decide) hev

/-- Diagonal evaluation witness at the identity: $\mathrm{diag}_t(\mathfrak{G}_1(x; t)) = 1$. -/
theorem evalDiagSingleHom_doubleGrothendieck_one :
    evalDiagSingleHom R (doubleGrothendieck R 1) = 1 := by simp

/-- Diagonal vanishing witness at $s_0$: $\mathrm{diag}_t(\mathfrak{G}_{s_0}(x; t)) = 0$. -/
theorem evalDiagSingleHom_doubleGrothendieck_simpleReflection_zero :
    evalDiagSingleHom R (doubleGrothendieck R (simpleReflection 0)) = 0 := by
  rw [doubleGrothendieck_simpleReflection_zero, evalDiagSingleHom_xSubTSingle, tSubTSingle_self]

/-- Non-vanishing fixed-point evaluation witness at $\sigma = s_0 \ge s_0$:
$\mathrm{ev}_{s_0}(\mathfrak{G}_{s_0}(x; t)) = t_1 \ominus_\beta t_0$. -/
theorem evalPermSingleHom_swap_doubleGrothendieck_simpleReflection_zero :
    evalPermSingleHom R (Equiv.swap 0 1) (doubleGrothendieck R (simpleReflection 0)) =
      tSubTSingle R 1 0 := by
  rw [doubleGrothendieck_simpleReflection_zero, evalPermSingleHom_xSubTSingle,
    Equiv.swap_apply_left]

/-- Positive membership witness for `staircaseSubmodule`: $1 \in \mathcal{M}_1$. -/
theorem one_mem_staircaseSubmodule : (1 : DoubleGrothSinglePoly R) ∈ staircaseSubmodule R 1 := by
  simp [mem_staircaseSubmodule_iff, MvPolynomial.degreeOf_one]

/-- Negative membership witness for `staircaseSubmodule`: over any nontrivial commutative ring $R$,
$x_0 \notin \mathcal{M}_1$. -/
theorem xSinglePoly_zero_notMem_staircaseSubmodule_one [Nontrivial R] :
    xSinglePoly R 0 ∉ staircaseSubmodule R 1 := by
  intro h
  have hd := (mem_staircaseSubmodule_iff.mp h).2 0 Nat.zero_lt_one
  rw [xSinglePoly_def, MvPolynomial.degreeOf_X] at hd; simp at hd

end Witnesses

end PaperLib.Combinatorics.DoubleGrothendieck
