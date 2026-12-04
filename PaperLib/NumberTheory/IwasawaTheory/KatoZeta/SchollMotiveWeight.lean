module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Scholl Motives and Symmetric-Power Realizations for Weight $k \ge 2$

Algebraic and representation-theoretic foundations of A. J. Scholl's canonical Kuga–Sato
Chow-motive projector $\varepsilon_k$ for cuspidal modular forms of weight $k \ge 2$ (*Invent.
Math.* 100 (1990), 419–430, §§1–4) and the $\mathrm{Sym}^{k-2}$ coefficient realization underlying
K. Kato's Euler system (*Astérisque* 295 (2004), §2, §§4.9–4.10):

1. **Kuga–Sato symmetries and Scholl's projector $\varepsilon_k$**: `KugaSatoModule` actions of
   $((\mathbb{Z}/N\mathbb{Z})^2)^r \rtimes (\mu_2^r \rtimes S_r)$, rational projectors
   `transAvgMap`, `signAltMap`, `permAltMap`, pairwise commutativity across semidirect twists, and
   composite idempotence `schollProj_idem` and `mem_range_schollProj_iff`.
2. **Koszul sign cancellation and $\mathrm{GL}_2$-equivariant $\mathrm{Sym}^{k-2}$ realization**:
   Künneth parity vanishing (`signAltMap_kunneth_eq_zero_of_ne_one`), Koszul sign cancellation
   (`koszul_sign_mul_self`, `schollProj_h1KugaSatoModule_eq_symTensorMap`) on `TensorSpace2D E r`,
   $M_2(E)$-equivariant isomorphism `symTensorHomogPolyEquiv` onto `HomogSymPoly E r`, rank $k - 1$
   (`finrank_modularSymWeight`), and explicit low-weight formulas for $k = 2, 3, 4$.
3. **Small-characteristic sharpness**: breakdown of $(k - 2)!$ for primes $p \le k - 2$
   (`not_isUnit_factorial_two_zmod_two`, `unnormalizedSym_eq_zero_on_diag_mod_two`,
   `isUnit_factorial_weight_sub_two_zmod_iff`), characterizing the Fontaine–Lafaille prime range
   $p > k - 2$.

## Main declarations

* `NumberTheory.IwasawaTheory.KatoZeta.KugaSatoModule`,
  `NumberTheory.IwasawaTheory.KatoZeta.transAvgMap`,
  `NumberTheory.IwasawaTheory.KatoZeta.signAltMap`,
  `NumberTheory.IwasawaTheory.KatoZeta.permAltMap`,
  `NumberTheory.IwasawaTheory.KatoZeta.schollProj`,
  `NumberTheory.IwasawaTheory.KatoZeta.schollProj_idem`,
  `NumberTheory.IwasawaTheory.KatoZeta.mem_range_schollProj_iff`.
* `NumberTheory.IwasawaTheory.KatoZeta.TensorSpace2D`,
  `NumberTheory.IwasawaTheory.KatoZeta.HomogSymPoly`,
  `NumberTheory.IwasawaTheory.KatoZeta.schollProj_h1KugaSatoModule_eq_symTensorMap`,
  `NumberTheory.IwasawaTheory.KatoZeta.symTensorHomogPolyEquiv`,
  `NumberTheory.IwasawaTheory.KatoZeta.symTensorHomogPolyEquiv_matAct`,
  `NumberTheory.IwasawaTheory.KatoZeta.finrank_modularSymWeight`.
* `NumberTheory.IwasawaTheory.KatoZeta.not_isUnit_factorial_two_zmod_two`,
  `NumberTheory.IwasawaTheory.KatoZeta.unnormalizedSym_eq_zero_on_diag_mod_two`,
  `NumberTheory.IwasawaTheory.KatoZeta.isUnit_factorial_weight_sub_two_zmod_iff`.
-/

@[expose] public section

namespace NumberTheory.IwasawaTheory.KatoZeta

/-! ### 1. Kuga–Sato Fiber-Product Symmetries and Scholl's Canonical Projector -/

section KugaSatoProjector

/-- Coordinatewise exclusive-or group operation on $(\mu_2)^r \cong (\mathrm{Fin}\,r \to
\mathrm{Bool})$. -/
def signXor {r : ℕ} (ε₁ ε₂ : Fin r → Bool) : Fin r → Bool := fun i ↦ bne (ε₁ i) (ε₂ i)

@[simp]
theorem signXor_false_left {r : ℕ} (ε : Fin r → Bool) : signXor (fun _ ↦ false) ε = ε :=
  funext fun i ↦ by simp [signXor]

@[simp]
theorem signXor_false_right {r : ℕ} (ε : Fin r → Bool) : signXor ε (fun _ ↦ false) = ε :=
  funext fun i ↦ by simp [signXor]

@[simp]
theorem signXor_self {r : ℕ} (ε : Fin r → Bool) : signXor ε ε = fun _ ↦ false :=
  funext fun i ↦ by simp [signXor]

private lemma signXor_assoc {r : ℕ} (ε₁ ε₂ ε₃ : Fin r → Bool) :
    signXor (signXor ε₁ ε₂) ε₃ = signXor ε₁ (signXor ε₂ ε₃) :=
  funext fun i ↦ by simp [signXor, Bool.bne_assoc]

private lemma signXor_cancel_left {r : ℕ} (ε₁ ε₂ : Fin r → Bool) :
    signXor ε₁ (signXor ε₁ ε₂) = ε₂ := by
  rw [← signXor_assoc, signXor_self, signXor_false_left]

private def signXorEquiv {r : ℕ} (ε : Fin r → Bool) : (Fin r → Bool) ≃ (Fin r → Bool) :=
  ⟨signXor ε, signXor ε, signXor_cancel_left ε, signXor_cancel_left ε⟩

/-- Number of active sign-flip coordinates $\#\{i \in \mathrm{Fin}\,r \mid \epsilon_i\}$. -/
def signParity {r : ℕ} (ε : Fin r → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ ε i = true).card

@[simp]
theorem signParity_false (r : ℕ) : signParity (fun _ : Fin r ↦ false) = 0 := by simp [signParity]

/-- Single-coordinate fiberwise sign flip $e_i \in (\mathrm{Fin}\,r \to \mathrm{Bool})$. -/
def singleSign {r : ℕ} (i : Fin r) : Fin r → Bool := fun j ↦ decide (j = i)

private lemma signParity_singleSign {r : ℕ} (i : Fin r) : signParity (singleSign i) = 1 := by
  unfold signParity singleSign
  have hf : (Finset.univ.filter fun j : Fin r ↦ decide (j = i) = true) = {i} := by
    ext j
    simp
  rw [hf, Finset.card_singleton]

/-- Alternating joint sign character $\chi_{\mathrm{sign}}(\epsilon) = (-1)^{|\epsilon|}$ in $E$. -/
def signChar (E : Type*) [CommRing E] {r : ℕ} (ε : Fin r → Bool) : E := (-1 : E) ^ signParity ε

@[simp]
theorem signChar_false (E : Type*) [CommRing E] (r : ℕ) :
    signChar E (fun _ : Fin r ↦ false) = 1 := by simp [signChar]

private lemma signChar_singleSign (E : Type*) [CommRing E] {r : ℕ} (i : Fin r) :
    signChar E (singleSign i) = -1 := by rw [signChar, signParity_singleSign, pow_one]

private lemma signChar_eq_prod (E : Type*) [CommRing E] {r : ℕ} (ε : Fin r → Bool) :
    signChar E ε = ∏ i : Fin r, (if ε i = true then (-1 : E) else 1) := by
  unfold signChar signParity
  have hf : ∀ i : Fin r,
      (if ε i = true then (-1 : E) else 1) = (-1 : E) ^ (if ε i = true then 1 else 0) := fun i ↦ by
    cases ε i
    · simp
    · simp
  simp_rw [hf]
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.card_filter]

private lemma ite_bne_mul {E : Type*} [CommRing E] (b₁ b₂ : Bool) (c : E) (hc : c * c = 1) :
    (if bne b₁ b₂ = true then c else 1) =
      (if b₁ = true then c else 1) * (if b₂ = true then c else 1) := by
  cases b₁
  · cases b₂
    · simp
    · simp
  · cases b₂
    · simp
    · simp [hc]

/-- Multiplicativity of `signChar` under coordinatewise `signXor`. -/
theorem signChar_signXor (E : Type*) [CommRing E] {r : ℕ} (ε₁ ε₂ : Fin r → Bool) :
    signChar E (signXor ε₁ ε₂) = signChar E ε₁ * signChar E ε₂ := by
  rw [signChar_eq_prod, signChar_eq_prod, signChar_eq_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ ite_bne_mul (ε₁ i) (ε₂ i) (-1) (by ring)

private lemma signChar_mul_self (E : Type*) [CommRing E] {r : ℕ} (ε : Fin r → Bool) :
    signChar E ε * signChar E ε = 1 := by
  rw [← signChar_signXor, signXor_self, signChar_false]

/-- Semidirect conjugation action of $\epsilon \in (\mu_2)^r$ negating $N$-torsion coordinates. -/
def signTwistTrans {r N : ℕ} (ε : Fin r → Bool)
    (t : Fin r → ZMod N × ZMod N) : Fin r → ZMod N × ZMod N :=
  fun i ↦ if ε i = true then -t i else t i

@[simp]
theorem signTwistTrans_involutive {r N : ℕ} (ε : Fin r → Bool) (t : Fin r → ZMod N × ZMod N) :
    signTwistTrans ε (signTwistTrans ε t) = t :=
  funext fun i ↦ by
    cases h : ε i
    · simp [signTwistTrans, h]
    · simp [signTwistTrans, h]

private def signTwistTransEquiv {r N : ℕ} (ε : Fin r → Bool) :
    (Fin r → ZMod N × ZMod N) ≃ (Fin r → ZMod N × ZMod N) :=
  ⟨signTwistTrans ε, signTwistTrans ε, signTwistTrans_involutive ε, signTwistTrans_involutive ε⟩

/-- Semidirect conjugation action of $\sigma \in S_r$ permuting sign coordinates. -/
def permSignCoord {r : ℕ} (σ : Equiv.Perm (Fin r)) (ε : Fin r → Bool) : Fin r → Bool :=
  fun i ↦ ε (σ⁻¹ i)

private def permSignCoordEquiv {r : ℕ} (σ : Equiv.Perm (Fin r)) : (Fin r → Bool) ≃ (Fin r → Bool) :=
  ⟨permSignCoord σ, permSignCoord σ⁻¹,
    fun _ ↦ funext fun _ ↦ by simp [permSignCoord],
    fun _ ↦ funext fun _ ↦ by simp [permSignCoord]⟩

@[simp]
theorem signParity_permSignCoord {r : ℕ} (σ : Equiv.Perm (Fin r)) (ε : Fin r → Bool) :
    signParity (permSignCoord σ ε) = signParity ε := by
  unfold signParity permSignCoord
  refine Finset.card_bij (fun i _ ↦ σ⁻¹ i) (fun _ hi ↦ by simpa using hi)
    (fun _ _ _ _ hEq ↦ σ⁻¹.injective hEq) fun j hj ↦ ⟨σ j, by simpa using hj, by simp⟩

@[simp]
theorem signChar_permSignCoord (E : Type*) [CommRing E] {r : ℕ}
    (σ : Equiv.Perm (Fin r)) (ε : Fin r → Bool) :
    signChar E (permSignCoord σ ε) = signChar E ε := by simp [signChar]

/-- Semidirect conjugation action of $\sigma \in S_r$ permuting $N$-torsion coordinates. -/
def permTransCoord {r N : ℕ} (σ : Equiv.Perm (Fin r))
    (t : Fin r → ZMod N × ZMod N) : Fin r → ZMod N × ZMod N := fun i ↦ t (σ⁻¹ i)

private def permTransCoordEquiv {r N : ℕ} (σ : Equiv.Perm (Fin r)) :
    (Fin r → ZMod N × ZMod N) ≃ (Fin r → ZMod N × ZMod N) :=
  ⟨permTransCoord σ, permTransCoord σ⁻¹,
    fun _ ↦ funext fun _ ↦ by simp [permTransCoord],
    fun _ ↦ funext fun _ ↦ by simp [permTransCoord]⟩

/-- Linear representation of the Kuga–Sato fiber-product symmetry group
$((\mathbb{Z}/N\mathbb{Z})^2)^r \rtimes (\mu_2^r \rtimes S_r)$ on an $E$-module $M$. -/
structure KugaSatoModule (E : Type*) (r N : ℕ) (M : Type*)
    [CommRing E] [AddCommGroup M] [Module E M] where
  /-- Linear action of $N$-torsion translations $t \in ((\mathbb{Z}/N\mathbb{Z})^2)^r$. -/
  transAct : (Fin r → ZMod N × ZMod N) → (M →ₗ[E] M)
  /-- Linear action of fiberwise sign flips $\epsilon \in (\mu_2)^r$. -/
  signAct : (Fin r → Bool) → (M →ₗ[E] M)
  /-- Linear action of factor permutations $\sigma \in S_r$. -/
  permAct : Equiv.Perm (Fin r) → (M →ₗ[E] M)
  /-- Identity law for translation by $0$. -/
  transAct_zero : transAct 0 = LinearMap.id
  /-- Homomorphism law for $N$-torsion translations. -/
  transAct_add : ∀ s t, transAct (s + t) = transAct s ∘ₗ transAct t
  /-- Identity law for the trivial sign tuple. -/
  signAct_false : signAct (fun _ ↦ false) = LinearMap.id
  /-- Homomorphism law for coordinatewise sign flips. -/
  signAct_xor : ∀ ε₁ ε₂, signAct (signXor ε₁ ε₂) = signAct ε₁ ∘ₗ signAct ε₂
  /-- Identity law for the identity permutation. -/
  permAct_one : permAct 1 = LinearMap.id
  /-- Homomorphism law for factor permutations. -/
  permAct_mul : ∀ σ τ, permAct (σ * τ) = permAct σ ∘ₗ permAct τ
  /-- Semidirect relation between fiberwise sign flips and $N$-torsion translations. -/
  sign_conj_trans : ∀ ε t, signAct ε ∘ₗ transAct t = transAct (signTwistTrans ε t) ∘ₗ signAct ε
  /-- Semidirect relation between factor permutations and $N$-torsion translations. -/
  perm_conj_trans : ∀ σ t, permAct σ ∘ₗ transAct t = transAct (permTransCoord σ t) ∘ₗ permAct σ
  /-- Semidirect relation between factor permutations and fiberwise sign flips. -/
  perm_conj_sign : ∀ σ ε, permAct σ ∘ₗ signAct ε = signAct (permSignCoord σ ε) ∘ₗ permAct σ

/-- Koszul sign cancellation: $\mathrm{sgn}(\sigma)^2 = +1$ in any commutative ring $E$. -/
theorem koszul_sign_mul_self (E : Type*) [CommRing E] {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    ((Equiv.Perm.sign σ : ℤ) : E) * ((Equiv.Perm.sign σ : ℤ) : E) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h]
    norm_num
  · rw [h]
    norm_num

section Projectors

variable {E M : Type*} {r N : ℕ} [Field E] [AddCommGroup M] [Module E M]

/-- Rational translation-invariance projector $P_{\mathrm{trans}} = \frac{1}{N^{2r}} \sum_t t$. -/
noncomputable def transAvgMap [NeZero N] (A : KugaSatoModule E r N M) : M →ₗ[E] M :=
  ((N : E) ^ (2 * r))⁻¹ • ∑ t : Fin r → ZMod N × ZMod N, A.transAct t

/-- Rational sign-oddness projector $P_{\mathrm{sign}} = \frac{1}{2^r} \sum_\epsilon
(-1)^{|\epsilon|} \epsilon$. -/
noncomputable def signAltMap (A : KugaSatoModule E r N M) : M →ₗ[E] M :=
  ((2 : E) ^ r)⁻¹ • ∑ ε : Fin r → Bool, signChar E ε • A.signAct ε

/-- Rational signed permutation anti-symmetrizer $P_{\mathrm{perm}} = \frac{1}{r!} \sum_\sigma
\mathrm{sgn}(\sigma)\,\sigma$. -/
noncomputable def permAltMap (A : KugaSatoModule E r N M) : M →ₗ[E] M :=
  (Nat.factorial r : E)⁻¹ •
    ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : E) • A.permAct σ

/-- Scholl's canonical Chow-motive projector $\varepsilon_k = P_{\mathrm{perm}} \circ
P_{\mathrm{sign}} \circ P_{\mathrm{trans}}$ (Scholl 1990, §1.1.2). -/
noncomputable def schollProj [NeZero N] (A : KugaSatoModule E r N M) : M →ₗ[E] M :=
  permAltMap A ∘ₗ signAltMap A ∘ₗ transAvgMap A

/-- Left-absorption of $N$-torsion translations by `transAvgMap`. -/
theorem transAct_comp_transAvgMap [NeZero N] (A : KugaSatoModule E r N M)
    (t : Fin r → ZMod N × ZMod N) :
    A.transAct t ∘ₗ transAvgMap A = transAvgMap A := by
  refine LinearMap.ext fun x ↦ ?_
  unfold transAvgMap
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  congr 1
  refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans
    (Fintype.sum_equiv (Equiv.addLeft t) _ _ fun _ ↦ rfl)
  exact (LinearMap.congr_fun (A.transAct_add t s) x).symm

/-- Left-absorption of fiberwise sign flips by `signAltMap` with eigenvalue $(-1)^{|\epsilon|}$. -/
theorem signAct_comp_signAltMap (A : KugaSatoModule E r N M) (ε : Fin r → Bool) :
    A.signAct ε ∘ₗ signAltMap A = signChar E ε • signAltMap A := by
  refine LinearMap.ext fun x ↦ ?_
  unfold signAltMap
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  rw [smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine (Finset.sum_congr rfl fun δ _ ↦ ?_).trans
    (Fintype.sum_equiv (signXorEquiv ε) _ _ fun _ ↦ rfl)
  dsimp [signXorEquiv]
  have hxor : A.signAct ε (A.signAct δ x) = A.signAct (signXor ε δ) x :=
    (LinearMap.congr_fun (A.signAct_xor ε δ) x).symm
  rw [hxor, signChar_signXor, smul_smul, ← mul_assoc, signChar_mul_self, one_mul]

/-- Every coordinate sign flip $[-1]_i$ acts by $-1$ on the image of `signAltMap`. -/
theorem signAct_single_signAltMap (A : KugaSatoModule E r N M) (i : Fin r) :
    A.signAct (singleSign i) ∘ₗ signAltMap A = -signAltMap A := by
  rw [signAct_comp_signAltMap, signChar_singleSign, neg_one_smul]

/-- Left-absorption of permutations $\sigma \in S_r$ by `permAltMap` with eigenvalue
$\mathrm{sgn}(\sigma)$. -/
theorem permAct_comp_permAltMap (A : KugaSatoModule E r N M) (σ : Equiv.Perm (Fin r)) :
    A.permAct σ ∘ₗ permAltMap A = ((Equiv.Perm.sign σ : ℤ) : E) • permAltMap A := by
  refine LinearMap.ext fun x ↦ ?_
  unfold permAltMap
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  rw [smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine (Finset.sum_congr rfl fun τ _ ↦ ?_).trans
    (Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ ↦ rfl)
  change _ = ((Equiv.Perm.sign σ : ℤ) : E) •
    (((Equiv.Perm.sign (σ * τ) : ℤ) : E) • A.permAct (σ * τ) x)
  have hmul_act : A.permAct σ (A.permAct τ x) = A.permAct (σ * τ) x :=
    (LinearMap.congr_fun (A.permAct_mul σ τ) x).symm
  have hmul_sgn : ((Equiv.Perm.sign (σ * τ) : ℤ) : E) =
      ((Equiv.Perm.sign σ : ℤ) : E) * ((Equiv.Perm.sign τ : ℤ) : E) := by
    rw [map_mul]
    push_cast
    rfl
  rw [hmul_act, hmul_sgn, smul_smul, ← mul_assoc, koszul_sign_mul_self, one_mul]

private lemma weightedSum_comp_transAvgMap [NeZero N] {G : Type*} [Fintype G]
    (A : KugaSatoModule E r N M) (c : E) (w : G → E) (act : G → (M →ₗ[E] M))
    (twist : G → (Fin r → ZMod N × ZMod N) ≃ (Fin r → ZMod N × ZMod N))
    (hconj : ∀ g t, act g ∘ₗ A.transAct t = A.transAct (twist g t) ∘ₗ act g) :
    (c • ∑ g : G, w g • act g) ∘ₗ transAvgMap A =
      transAvgMap A ∘ₗ (c • ∑ g : G, w g • act g) := by
  refine LinearMap.ext fun x ↦ ?_
  unfold transAvgMap
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul]
  rw [mul_comm]
  congr 1
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans
    (Fintype.sum_equiv (twist g) _ _ fun _ ↦ (map_smul (A.transAct _) _ _).symm)
  exact congrArg (w g • ·) (LinearMap.congr_fun (hconj g t) x)

/-- Commutativity $P_{\mathrm{sign}} \circ P_{\mathrm{trans}} = P_{\mathrm{trans}} \circ
P_{\mathrm{sign}}$ across the semidirect negation twist. -/
theorem signAltMap_comp_transAvgMap [NeZero N] (A : KugaSatoModule E r N M) :
    signAltMap A ∘ₗ transAvgMap A = transAvgMap A ∘ₗ signAltMap A :=
  weightedSum_comp_transAvgMap A _ _ _ signTwistTransEquiv A.sign_conj_trans

/-- Commutativity $P_{\mathrm{perm}} \circ P_{\mathrm{trans}} = P_{\mathrm{trans}} \circ
P_{\mathrm{perm}}$ across coordinate permutation of torsion. -/
theorem permAltMap_comp_transAvgMap [NeZero N] (A : KugaSatoModule E r N M) :
    permAltMap A ∘ₗ transAvgMap A = transAvgMap A ∘ₗ permAltMap A :=
  weightedSum_comp_transAvgMap A _ _ _ permTransCoordEquiv A.perm_conj_trans

/-- Commutativity $P_{\mathrm{perm}} \circ P_{\mathrm{sign}} = P_{\mathrm{sign}} \circ
P_{\mathrm{perm}}$ via parity invariance of `permSignCoord`. -/
theorem permAltMap_comp_signAltMap (A : KugaSatoModule E r N M) :
    permAltMap A ∘ₗ signAltMap A = signAltMap A ∘ₗ permAltMap A := by
  refine LinearMap.ext fun x ↦ ?_
  unfold permAltMap signAltMap
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul]
  rw [mul_comm]
  congr 1
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  refine (Finset.sum_congr rfl fun ε _ ↦ ?_).trans
    (Fintype.sum_equiv (permSignCoordEquiv σ) _ _ fun _ ↦ rfl)
  dsimp [permSignCoordEquiv]
  have hp : A.permAct σ (A.signAct ε x) = A.signAct (permSignCoord σ ε) (A.permAct σ x) :=
    LinearMap.congr_fun (A.perm_conj_sign σ ε) x
  rw [map_smul, hp, map_smul, signChar_permSignCoord, smul_comm]

private lemma sum_const_inv_card {ι : Type*} [Fintype ι] {c : E}
    (hc : c * (Fintype.card ι : E) = 1) (m : M) : c • (∑ _i : ι, m) = m := by
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul E, smul_smul, hc, one_smul]

section CharZeroIdempotence

variable [CharZero E]

private lemma inv_mul_card_torsion [NeZero N] :
    ((N : E) ^ (2 * r))⁻¹ * (Fintype.card (Fin r → ZMod N × ZMod N) : E) = 1 := by
  have hcard : (Fintype.card (Fin r → ZMod N × ZMod N) : E) = (N : E) ^ (2 * r) := by
    rw [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    push_cast
    rw [pow_mul, sq]
  rw [hcard]
  exact inv_mul_cancel₀ (pow_ne_zero (2 * r) (Nat.cast_ne_zero.mpr (NeZero.ne N)))

private lemma inv_mul_card_sign :
    ((2 : E) ^ r)⁻¹ * (Fintype.card (Fin r → Bool) : E) = 1 := by
  have hcard : (Fintype.card (Fin r → Bool) : E) = (2 : E) ^ r := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rfl
  rw [hcard]
  exact inv_mul_cancel₀ (pow_ne_zero r two_ne_zero)

private lemma inv_mul_card_perm :
    (Nat.factorial r : E)⁻¹ * (Fintype.card (Equiv.Perm (Fin r)) : E) = 1 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))

/-- Exact idempotence $P_{\mathrm{trans}}^2 = P_{\mathrm{trans}}$ of the translation projector. -/
theorem transAvgMap_idem [NeZero N] (A : KugaSatoModule E r N M) :
    transAvgMap A ∘ₗ transAvgMap A = transAvgMap A := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply]
  nth_rw 1 [transAvgMap]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply]
  have hterm : ∀ t, A.transAct t (transAvgMap A x) = transAvgMap A x := fun t ↦
    LinearMap.congr_fun (transAct_comp_transAvgMap A t) x
  rw [Finset.sum_congr rfl fun t _ ↦ hterm t]
  exact sum_const_inv_card (inv_mul_card_torsion (E := E) (r := r) (N := N)) _

/-- Exact idempotence $P_{\mathrm{sign}}^2 = P_{\mathrm{sign}}$ of the sign-oddness projector. -/
theorem signAltMap_idem (A : KugaSatoModule E r N M) :
    signAltMap A ∘ₗ signAltMap A = signAltMap A := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply]
  nth_rw 1 [signAltMap]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply]
  have hterm : ∀ ε : Fin r → Bool, signChar E ε • A.signAct ε (signAltMap A x) = signAltMap A x :=
    fun ε ↦ by
      have habs : A.signAct ε (signAltMap A x) = signChar E ε • signAltMap A x :=
        LinearMap.congr_fun (signAct_comp_signAltMap A ε) x
      rw [habs, smul_smul, signChar_mul_self, one_smul]
  rw [Finset.sum_congr rfl fun ε _ ↦ hterm ε]
  exact sum_const_inv_card (inv_mul_card_sign (E := E) (r := r)) _

/-- Exact idempotence $P_{\mathrm{perm}}^2 = P_{\mathrm{perm}}$ of `permAltMap`. -/
theorem permAltMap_idem (A : KugaSatoModule E r N M) :
    permAltMap A ∘ₗ permAltMap A = permAltMap A := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply]
  nth_rw 1 [permAltMap]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin r),
      ((Equiv.Perm.sign σ : ℤ) : E) • A.permAct σ (permAltMap A x) = permAltMap A x := fun σ ↦ by
    have habs : A.permAct σ (permAltMap A x) = ((Equiv.Perm.sign σ : ℤ) : E) • permAltMap A x :=
      LinearMap.congr_fun (permAct_comp_permAltMap A σ) x
    rw [habs, smul_smul, koszul_sign_mul_self, one_smul]
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ]
  exact sum_const_inv_card (inv_mul_card_perm (E := E) (r := r)) _

/-- Scholl's composite projector $\varepsilon_k = P_{\mathrm{perm}} \circ P_{\mathrm{sign}} \circ
P_{\mathrm{trans}}$ is an exact idempotent (`schollProj ∘ₗ schollProj = schollProj`). -/
theorem schollProj_idem [NeZero N] (A : KugaSatoModule E r N M) :
    schollProj A ∘ₗ schollProj A = schollProj A := by
  calc
    schollProj A ∘ₗ schollProj A
      = permAltMap A ∘ₗ signAltMap A ∘ₗ (transAvgMap A ∘ₗ permAltMap A) ∘ₗ
          signAltMap A ∘ₗ transAvgMap A := rfl
    _ = permAltMap A ∘ₗ (signAltMap A ∘ₗ permAltMap A) ∘ₗ
          (transAvgMap A ∘ₗ signAltMap A) ∘ₗ transAvgMap A := by
      rw [← permAltMap_comp_transAvgMap]
      rfl
    _ = (permAltMap A ∘ₗ permAltMap A) ∘ₗ (signAltMap A ∘ₗ signAltMap A) ∘ₗ
          (transAvgMap A ∘ₗ transAvgMap A) := by
      rw [← permAltMap_comp_signAltMap, ← signAltMap_comp_transAvgMap]
      rfl
    _ = schollProj A := by
      rw [permAltMap_idem, signAltMap_idem, transAvgMap_idem]
      rfl

/-- Characterization of $\mathrm{im}(\varepsilon_k)$ as the simultaneous
$(1, (-1)^{|\epsilon|}, \mathrm{sgn})$-isotypic subspace of $M$. -/
theorem mem_range_schollProj_iff [NeZero N] (A : KugaSatoModule E r N M) (m : M) :
    m ∈ LinearMap.range (schollProj A) ↔
      (∀ t, A.transAct t m = m) ∧
      (∀ ε, A.signAct ε m = signChar E ε • m) ∧
      (∀ σ, A.permAct σ m = ((Equiv.Perm.sign σ : ℤ) : E) • m) := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun t ↦ ?_, fun ε ↦ ?_, fun σ ↦ ?_⟩
    · have hcomm : schollProj A = transAvgMap A ∘ₗ permAltMap A ∘ₗ signAltMap A := by
        unfold schollProj
        rw [← LinearMap.comp_assoc, permAltMap_comp_signAltMap, LinearMap.comp_assoc,
          permAltMap_comp_transAvgMap, ← LinearMap.comp_assoc, signAltMap_comp_transAvgMap,
          LinearMap.comp_assoc]
      rw [hcomm]
      exact LinearMap.congr_fun (transAct_comp_transAvgMap A t) (permAltMap A (signAltMap A x))
    · have hcomm : schollProj A = signAltMap A ∘ₗ permAltMap A ∘ₗ transAvgMap A := by
        unfold schollProj
        rw [← LinearMap.comp_assoc, permAltMap_comp_signAltMap, LinearMap.comp_assoc]
      rw [hcomm]
      exact LinearMap.congr_fun (signAct_comp_signAltMap A ε) (permAltMap A (transAvgMap A x))
    · exact LinearMap.congr_fun (permAct_comp_permAltMap A σ) (signAltMap A (transAvgMap A x))
  · rintro ⟨htrans, hsign, hperm⟩
    refine ⟨m, ?_⟩
    have hm_t : transAvgMap A m = m := by
      unfold transAvgMap
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, htrans]
      exact sum_const_inv_card (inv_mul_card_torsion (E := E) (r := r) (N := N)) m
    have hm_s : signAltMap A m = m := by
      unfold signAltMap
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, hsign, smul_smul, signChar_mul_self,
        one_smul]
      exact sum_const_inv_card (inv_mul_card_sign (E := E) (r := r)) m
    have hm_p : permAltMap A m = m := by
      unfold permAltMap
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, hperm, smul_smul, koszul_sign_mul_self,
        one_smul]
      exact sum_const_inv_card (inv_mul_card_perm (E := E) (r := r)) m
    simp [schollProj, hm_t, hm_s, hm_p]

end CharZeroIdempotence

end Projectors

end KugaSatoProjector

/-! ### 2. Koszul Sign Cancellation and the $\mathrm{Sym}^{k-2}$ Realization -/

section SymmetricPower

/-- The $r$-fold tensor space $(\mathrm{Fin}\,r \to \mathrm{Fin}\,2) \to E$ of
$(E^2)^{\otimes r}$. -/
abbrev TensorSpace2D (E : Type*) (r : ℕ) : Type _ := (Fin r → Fin 2) → E

/-- Homogeneous polynomial space of degree $r$ in $(X, Y)$ over $E$. -/
abbrev HomogSymPoly (E : Type*) (r : ℕ) : Type _ := Fin (r + 1) → E

/-- Evaluation $\sum_{j=0}^r P(j)\,x^{r - j} y^j$ of a degree-$r$ homogeneous polynomial. -/
def evalHomogPoly {E : Type*} [CommRing E] {r : ℕ} (P : HomogSymPoly E r) (xy : E × E) : E :=
  ∑ j : Fin (r + 1), P j * xy.1 ^ (r - j.val) * xy.2 ^ j.val

/-- Untwisted coordinate permutation action $(\tau_{\mathrm{perm}}(\sigma) T)(\alpha) =
T(\alpha \circ \sigma)$ on `TensorSpace2D E r`. -/
def untwistedPermAct {E : Type*} [CommRing E] {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    TensorSpace2D E r →ₗ[E] TensorSpace2D E r where
  toFun T α := T (α ∘ σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma untwistedPermAct_one {E : Type*} [CommRing E] {r : ℕ} :
    untwistedPermAct (E := E) (1 : Equiv.Perm (Fin r)) = LinearMap.id :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ rfl

private lemma untwistedPermAct_mul {E : Type*} [CommRing E] {r : ℕ} (σ τ : Equiv.Perm (Fin r)) :
    untwistedPermAct (E := E) (σ * τ) = untwistedPermAct σ ∘ₗ untwistedPermAct τ :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ rfl

/-- Unsigned rational tensor symmetrizer $\mathrm{Sym}_r = \frac{1}{r!} \sum_{\sigma \in S_r}
\tau_{\mathrm{perm}}(\sigma)$ on `TensorSpace2D E r`. -/
noncomputable def symTensorMap {E : Type*} [Field E] {r : ℕ} :
    TensorSpace2D E r →ₗ[E] TensorSpace2D E r :=
  (Nat.factorial r : E)⁻¹ • ∑ σ : Equiv.Perm (Fin r), untwistedPermAct σ

/-- Symmetric $r$-tensor subspace $\mathcal{S}_r(E) = \mathrm{im}(\mathrm{Sym}_r)$. -/
noncomputable def SymTensorSubspace (E : Type*) [Field E] (r : ℕ) :
    Submodule E (TensorSpace2D E r) :=
  LinearMap.range (symTensorMap (E := E) (r := r))

/-- Degree-$1$ cohomological Kuga–Sato symmetry module on `TensorSpace2D E r` carrying the graded
Koszul cup-product sign $\mathrm{sgn}(\sigma)$ (Scholl 1990, §1.1.2). -/
def h1KugaSatoModule (E : Type*) [CommRing E] (r N : ℕ) :
    KugaSatoModule E r N (TensorSpace2D E r) where
  transAct _ := LinearMap.id
  signAct ε := signChar E ε • LinearMap.id
  permAct σ := ((Equiv.Perm.sign σ : ℤ) : E) • untwistedPermAct σ
  transAct_zero := rfl
  transAct_add _ _ := LinearMap.ext fun _ ↦ rfl
  signAct_false := by simp
  signAct_xor ε₁ ε₂ := LinearMap.ext fun _ ↦ by simp [signChar_signXor, mul_smul]
  permAct_one := LinearMap.ext fun _ ↦ by simp [untwistedPermAct_one]
  permAct_mul σ τ := LinearMap.ext fun _ ↦ by
    rw [map_mul]
    push_cast
    simp [untwistedPermAct_mul, mul_smul]
  sign_conj_trans _ _ := LinearMap.ext fun _ ↦ rfl
  perm_conj_trans _ _ := LinearMap.ext fun _ ↦ rfl
  perm_conj_sign σ ε := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
      signChar_permSignCoord]
    exact smul_comm _ _ _

/-- Graded Künneth sign module on $(\mathrm{Fin}\,r \to \mathrm{Fin}\,3) \to E$, where $[-1]_i$
acts on a degree tuple $d$ by $(-1)^{d_i}$ and $\sigma \in S_r$ permutes degree coordinates. -/
def kunnethSignModule (E : Type*) [CommRing E] (r N : ℕ) :
    KugaSatoModule E r N ((Fin r → Fin 3) → E) where
  transAct _ := LinearMap.id
  signAct ε :=
    { toFun f d := (∏ i : Fin r, if ε i = true then (-1 : E) ^ (d i).val else 1) * f d
      map_add' f g := funext fun d ↦ mul_add _ (f d) (g d)
      map_smul' c f := funext fun d ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  permAct σ := { toFun f d := f (d ∘ σ), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  transAct_zero := rfl
  transAct_add _ _ := LinearMap.ext fun _ ↦ rfl
  signAct_false := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp
  signAct_xor ε₁ ε₂ := LinearMap.ext fun _ ↦ funext fun d ↦ by
    dsimp
    rw [← mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ite_bne_mul (ε₁ i) (ε₂ i) ((-1 : E) ^ (d i).val) ?_
    rw [← pow_add]
    exact (Even.add_self (d i).val).neg_one_pow
  permAct_one := LinearMap.ext fun _ ↦ rfl
  permAct_mul _ _ := LinearMap.ext fun _ ↦ rfl
  sign_conj_trans _ _ := LinearMap.ext fun _ ↦ rfl
  perm_conj_trans _ _ := LinearMap.ext fun _ ↦ rfl
  perm_conj_sign σ ε := LinearMap.ext fun _ ↦ funext fun d ↦ by
    dsimp [permSignCoord, Function.comp]
    congr 1
    refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans
      (Equiv.prod_comp σ fun j ↦ if ε (σ⁻¹ j) = true then (-1 : E) ^ (d j).val else 1)
    simp

/-- Künneth parity vanishing: at any degree tuple $d$ with $d_{i_0} \ne 1$ ($H^0$ or $H^2$ factor),
`signAltMap` vanishes identically. -/
theorem signAltMap_kunneth_eq_zero_of_ne_one {E : Type*} [Field E] [CharZero E]
    {r N : ℕ} (f : (Fin r → Fin 3) → E) (d : Fin r → Fin 3) (hd : ∃ i₀ : Fin r, d i₀ ≠ 1) :
    signAltMap (kunnethSignModule E r N) f d = 0 := by
  rcases hd with ⟨i₀, hi₀⟩
  have habs :=
    congrFun (LinearMap.congr_fun (signAct_single_signAltMap (kunnethSignModule E r N) i₀) f) d
  have hprod :
      (∏ i : Fin r, if singleSign i₀ i = true then (-1 : E) ^ (d i).val else 1) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    unfold singleSign
    by_cases hij : i = i₀
    · subst hij
      simp only [decide_true, ↓reduceIte]
      match hdi : d i with
      | 0 => norm_num
      | 1 => exact False.elim (hi₀ hdi)
      | 2 => norm_num
    · simp [hij]
  have hact_eq : (kunnethSignModule E r N).signAct (singleSign i₀)
      (signAltMap (kunnethSignModule E r N) f) d =
      signAltMap (kunnethSignModule E r N) f d := by
    dsimp [kunnethSignModule]
    rw [hprod, one_mul]
  rw [LinearMap.comp_apply, hact_eq, LinearMap.neg_apply, Pi.neg_apply] at habs
  have h2 : (2 : E) * (signAltMap (kunnethSignModule E r N) f d) = 0 := by linear_combination habs
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- On the degree-$1$ Kuga–Sato tensor space, `permAltMap` coincides with `symTensorMap`. -/
theorem permAltMap_h1KugaSatoModule_eq_symTensorMap {E : Type*} [Field E] (r N : ℕ) :
    permAltMap (h1KugaSatoModule E r N) = symTensorMap := by
  unfold permAltMap symTensorMap h1KugaSatoModule
  congr 1
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [smul_smul, koszul_sign_mul_self, one_smul]

/-- Scholl's full Kuga–Sato projector $\varepsilon_k$ on $H^1$-tensors reduces to `symTensorMap`
(Scholl 1990, §1.1.2–Theorem 1.2.1). -/
theorem schollProj_h1KugaSatoModule_eq_symTensorMap {E : Type*} [Field E] [CharZero E]
    (r N : ℕ) [NeZero N] :
    schollProj (h1KugaSatoModule E r N) = symTensorMap := by
  have htrans : transAvgMap (h1KugaSatoModule E r N) = LinearMap.id := by
    refine LinearMap.ext fun T ↦ ?_
    unfold transAvgMap h1KugaSatoModule
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.id_apply]
    exact sum_const_inv_card (inv_mul_card_torsion (E := E) (r := r) (N := N)) T
  have hsign : signAltMap (h1KugaSatoModule E r N) = LinearMap.id := by
    refine LinearMap.ext fun T ↦ ?_
    unfold signAltMap h1KugaSatoModule
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.id_apply, smul_smul,
      signChar_mul_self, one_smul]
    exact sum_const_inv_card (inv_mul_card_sign (E := E) (r := r)) T
  unfold schollProj
  rw [htrans, hsign, LinearMap.comp_id, LinearMap.comp_id,
    permAltMap_h1KugaSatoModule_eq_symTensorMap]

private lemma untwistedPermAct_comp_symTensorMap {E : Type*} [Field E] {r : ℕ}
    (σ : Equiv.Perm (Fin r)) :
    untwistedPermAct (E := E) σ ∘ₗ symTensorMap = symTensorMap := by
  refine LinearMap.ext fun T ↦ ?_
  unfold symTensorMap
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  congr 1
  refine (Finset.sum_congr rfl fun τ _ ↦ ?_).trans
    (Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ ↦ rfl)
  exact (LinearMap.congr_fun (untwistedPermAct_mul σ τ) T).symm

private lemma symTensorMap_idem {E : Type*} [Field E] [CharZero E] {r : ℕ} :
    (symTensorMap (E := E) (r := r)) ∘ₗ symTensorMap = symTensorMap := by
  rw [← permAltMap_h1KugaSatoModule_eq_symTensorMap (E := E) r 1]
  exact permAltMap_idem (h1KugaSatoModule E r 1)

private lemma mem_symTensorSubspace_iff {E : Type*} [Field E] [CharZero E] {r : ℕ}
    (T : TensorSpace2D E r) :
    T ∈ SymTensorSubspace E r ↔ ∀ σ : Equiv.Perm (Fin r), untwistedPermAct σ T = T := by
  constructor
  · rintro ⟨S, rfl⟩ σ
    exact LinearMap.congr_fun (untwistedPermAct_comp_symTensorMap σ) S
  · intro hinv
    refine ⟨T, ?_⟩
    unfold symTensorMap
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, hinv]
    exact sum_const_inv_card (inv_mul_card_perm (E := E) (r := r)) T

/-- Weight $w(\alpha) = \#\{i \in \mathrm{Fin}\,r \mid \alpha_i = 1\} \in \mathrm{Fin}\,(r + 1)$. -/
def multiIndexWeight {r : ℕ} (α : Fin r → Fin 2) : Fin (r + 1) :=
  ⟨(Finset.univ.filter fun i ↦ α i = 1).card,
    Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (Finset.univ.filter fun i ↦ α i = 1))⟩

/-- Canonical multi-index $\alpha^{(j)}$ taking value $1$ on the first $j$ coordinates. -/
def canonMultiIndex {r : ℕ} (j : Fin (r + 1)) : Fin r → Fin 2 :=
  fun i ↦ if i.val < j.val then 1 else 0

private def fin2SetEquiv (r : ℕ) : (Fin r → Fin 2) ≃ Finset (Fin r) where
  toFun α := Finset.univ.filter fun i ↦ α i = 1
  invFun S i := if i ∈ S then 1 else 0
  left_inv α := funext fun i ↦ by
    match h : α i with
    | 0 => simp [h]
    | 1 => simp [h]
  right_inv S := by
    ext i
    simp

private lemma multiIndexWeight_comp_perm {r : ℕ} (α : Fin r → Fin 2) (σ : Equiv.Perm (Fin r)) :
    multiIndexWeight (α ∘ σ) = multiIndexWeight α := by
  apply Fin.ext
  change (Finset.univ.filter fun i : Fin r ↦ α (σ i) = 1).card =
    (Finset.univ.filter fun i : Fin r ↦ α i = 1).card
  exact Finset.card_bij (fun i _ ↦ σ i) (fun _ hi ↦ by simpa using hi)
    (fun _ _ _ _ hEq ↦ σ.injective hEq) fun j hj ↦ ⟨σ⁻¹ j, by simpa using hj, by simp⟩

private lemma multiIndexWeight_canonMultiIndex {r : ℕ} (j : Fin (r + 1)) :
    multiIndexWeight (canonMultiIndex j) = j := by
  apply Fin.ext
  have hj : j.val ≤ r := Nat.le_of_lt_succ j.2
  have hfilter : (Finset.univ.filter fun i : Fin r ↦ canonMultiIndex j i = 1) =
      Finset.univ.filter fun i : Fin r ↦ i.val < j.val := by
    ext i
    simp [canonMultiIndex]
  change (Finset.univ.filter fun i : Fin r ↦ canonMultiIndex j i = 1).card = j.val
  rw [hfilter]
  have hbij : (Finset.univ.filter fun i : Fin r ↦ i.val < j.val).card =
      (Finset.univ : Finset (Fin j.val)).card := by
    apply Finset.card_bij (fun i hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin j.val))
    · intro _ _
      exact Finset.mem_univ _
    · intro _ _ _ _ hEq
      exact Fin.ext (congrArg (fun k : Fin j.val ↦ k.val) hEq)
    · intro k _
      exact ⟨⟨k.val, Nat.lt_of_lt_of_le k.2 hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩,
        rfl⟩
  rw [hbij, Finset.card_fin]

private lemma card_multiIndexWeight_eq (r : ℕ) (j : Fin (r + 1)) :
    (Finset.univ.filter fun α : Fin r → Fin 2 ↦ multiIndexWeight α = j).card =
      Nat.choose r j.val := by
  have hcard : (Finset.univ.filter fun α : Fin r → Fin 2 ↦ multiIndexWeight α = j).card =
      (Finset.powersetCard j.val (Finset.univ : Finset (Fin r))).card := by
    apply Finset.card_bij (fun α _ ↦ fin2SetEquiv r α)
    · intro α hα
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, multiIndexWeight, Fin.ext_iff] at hα
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hα⟩
    · intro _ _ _ _ hEq
      exact (fin2SetEquiv r).injective hEq
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine ⟨(fin2SetEquiv r).symm S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩,
        (fin2SetEquiv r).apply_symm_apply S⟩
      change (fin2SetEquiv r ((fin2SetEquiv r).symm S)).card = j.val
      rw [(fin2SetEquiv r).apply_symm_apply]
      exact hS.2
  rw [hcard, Finset.card_powersetCard, Finset.card_fin]

private lemma fin2_eq_of_eq_one_iff {u v : Fin 2} (h : u = 1 ↔ v = 1) : u = v := by
  match u, v with
  | 0, 0 => rfl
  | 0, 1 =>
    simp at h
  | 1, 0 =>
    simp at h
  | 1, 1 => rfl

private lemma exists_perm_comp_eq_of_multiIndexWeight_eq {r : ℕ} {α β : Fin r → Fin 2}
    (hw : multiIndexWeight α = multiIndexWeight β) : ∃ σ : Equiv.Perm (Fin r), α ∘ σ = β := by
  classical
  let Sα : Finset (Fin r) := Finset.univ.filter fun i ↦ α i = 1
  let Sβ : Finset (Fin r) := Finset.univ.filter fun i ↦ β i = 1
  have hcard : Sβ.card = Sα.card := (congrArg Fin.val hw).symm
  let e₁ : {x : Fin r // x ∈ Sβ} ≃ {x : Fin r // x ∈ Sα} := Fintype.equivOfCardEq (by simp [hcard])
  let e₀ : {x : Fin r // x ∉ Sβ} ≃ {x : Fin r // x ∉ Sα} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl, hcard])
  let σ : Equiv.Perm (Fin r) :=
    (Equiv.sumCompl (· ∈ Sβ)).symm.trans ((Equiv.sumCongr e₁ e₀).trans (Equiv.sumCompl (· ∈ Sα)))
  refine ⟨σ, funext fun i ↦ fin2_eq_of_eq_one_iff ?_⟩
  rw [Function.comp_apply, show (α (σ i) = 1) ↔ σ i ∈ Sα by simp [Sα],
    show (β i = 1) ↔ i ∈ Sβ by simp [Sβ]]
  by_cases hi : i ∈ Sβ
  · simp [σ, Equiv.sumCompl, hi, (e₁ ⟨i, hi⟩).2]
  · simp [σ, Equiv.sumCompl, hi, (e₀ ⟨i, hi⟩).2]

private lemma sym_tensor_eq_canon {E : Type*} [Field E] [CharZero E] {r : ℕ}
    (T : SymTensorSubspace E r) (α : Fin r → Fin 2) :
    T.1 α = T.1 (canonMultiIndex (multiIndexWeight α)) := by
  rcases exists_perm_comp_eq_of_multiIndexWeight_eq
    (multiIndexWeight_canonMultiIndex (multiIndexWeight α)) with ⟨σ, hσ⟩
  conv_lhs => rw [← hσ]
  exact congrFun ((mem_symTensorSubspace_iff T.1).mp T.2 σ) (canonMultiIndex (multiIndexWeight α))

/-- Explicit $E$-linear isomorphism $\Phi_r : \mathcal{S}_r(E) \xrightarrow{\sim}
\mathrm{HomogSymPoly}_E(r)$. -/
noncomputable def symTensorHomogPolyEquiv (E : Type*) [Field E] [CharZero E] (r : ℕ) :
    SymTensorSubspace E r ≃ₗ[E] HomogSymPoly E r where
  toFun T j := (Nat.choose r j.val : E) * T.1 (canonMultiIndex j)
  invFun P :=
    ⟨fun α ↦ (Nat.choose r (multiIndexWeight α).val : E)⁻¹ * P (multiIndexWeight α), by
      rw [mem_symTensorSubspace_iff]
      intro σ
      funext α
      change (Nat.choose r (multiIndexWeight (α ∘ σ)).val : E)⁻¹ *
          P (multiIndexWeight (α ∘ σ)) = _
      rw [multiIndexWeight_comp_perm]⟩
  left_inv T := by
    ext α
    have hc : (Nat.choose r (multiIndexWeight α).val : E) ≠ 0 :=
      Nat.cast_ne_zero.mpr
        (Nat.ne_of_gt (Nat.choose_pos (Nat.le_of_lt_succ (multiIndexWeight α).2)))
    dsimp
    rw [inv_mul_cancel_left₀ hc, ← sym_tensor_eq_canon T α]
  right_inv P := funext fun j ↦ by
    have hc : (Nat.choose r j.val : E) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (Nat.le_of_lt_succ j.2)))
    dsimp
    rw [multiIndexWeight_canonMultiIndex, mul_inv_cancel_left₀ hc]
  map_add' _ _ := funext fun _ ↦ by simp [mul_add]
  map_smul' _ _ := funext fun _ ↦ by simp [mul_left_comm]

/-- Left action of $g \in M_2(E)$ on `TensorSpace2D E r`. -/
def tensorMatAct {E : Type*} [CommRing E] {r : ℕ} (g : Matrix (Fin 2) (Fin 2) E) :
    TensorSpace2D E r →ₗ[E] TensorSpace2D E r where
  toFun T α := ∑ β : Fin r → Fin 2, (∏ i : Fin r, g (α i) (β i)) * T β
  map_add' _ _ := funext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by simp [Finset.mul_sum, mul_left_comm]

private lemma tensorMatAct_comp_untwistedPermAct {E : Type*} [CommRing E] {r : ℕ}
    (g : Matrix (Fin 2) (Fin 2) E) (σ : Equiv.Perm (Fin r)) :
    tensorMatAct (r := r) g ∘ₗ untwistedPermAct σ =
      untwistedPermAct σ ∘ₗ tensorMatAct (r := r) g := by
  refine LinearMap.ext fun T ↦ funext fun α ↦ ?_
  change (∑ β : Fin r → Fin 2, (∏ i : Fin r, g (α i) (β i)) * T (β ∘ σ)) =
    ∑ γ : Fin r → Fin 2, (∏ i : Fin r, g (α (σ i)) (γ i)) * T γ
  refine Fintype.sum_equiv (Equiv.arrowCongr σ⁻¹ (Equiv.refl (Fin 2))) _ _ fun β ↦ ?_
  change (∏ i : Fin r, g (α i) (β i)) * T (β ∘ σ) =
    (∏ i : Fin r, g (α (σ i)) (β (σ i))) * T (β ∘ σ)
  congr 1
  exact (Equiv.prod_comp σ fun i ↦ g (α i) (β i)).symm

private lemma tensorMatAct_comp_symTensorMap {E : Type*} [Field E] (r : ℕ)
    (g : Matrix (Fin 2) (Fin 2) E) :
    tensorMatAct (r := r) g ∘ₗ symTensorMap = symTensorMap ∘ₗ tensorMatAct (r := r) g := by
  refine LinearMap.ext fun T ↦ ?_
  unfold symTensorMap
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun σ _ ↦
    LinearMap.congr_fun (tensorMatAct_comp_untwistedPermAct g σ) T

/-- Polynomial substitution action $(g \cdot P)(X, Y) = P(a X + c Y, b X + d Y)$ of $g \in M_2(E)$
on `HomogSymPoly E r`. -/
noncomputable def homogPolyMatAct {E : Type*} [CommRing E] {r : ℕ}
    (g : Matrix (Fin 2) (Fin 2) E) : HomogSymPoly E r →ₗ[E] HomogSymPoly E r where
  toFun P j :=
    (∑ m : Fin (r + 1),
      Polynomial.C (P m) *
        (Polynomial.C (g 0 0) * Polynomial.X + Polynomial.C (g 1 0)) ^ (r - m.val) *
        (Polynomial.C (g 0 1) * Polynomial.X + Polynomial.C (g 1 1)) ^ m.val).coeff (r - j.val)
  map_add' _ _ := funext fun _ ↦ by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, Polynomial.coeff_add]
  map_smul' c P := funext fun j ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Polynomial.C_mul]
    rw [← Polynomial.coeff_C_mul, Finset.mul_sum]
    exact congrArg (fun q : Polynomial E ↦ q.coeff (r - j.val))
      (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma card_filter_zero_eq_sub {r : ℕ} (γ : Fin r → Fin 2) :
    (Finset.univ.filter fun i : Fin r ↦ γ i = 0).card = r - (multiIndexWeight γ).val := by
  have hcompl : (Finset.univ.filter fun i : Fin r ↦ γ i = 0) =
      (Finset.univ.filter fun i : Fin r ↦ γ i = 1)ᶜ := by
    ext i
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    match h : γ i with
    | 0 => simp
    | 1 => simp
  rw [hcompl, Finset.card_compl, Fintype.card_fin]
  rfl

private lemma prod_vec_eq_pow {R : Type*} [CommRing R] {r : ℕ} (x y : R) (γ : Fin r → Fin 2) :
    (∏ i : Fin r, if γ i = 0 then x else y) =
      x ^ (r - (multiIndexWeight γ).val) * y ^ (multiIndexWeight γ).val := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin r))
    (fun i : Fin r ↦ γ i = 0)]
  have h0 : (∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ γ i = 0), if γ i = 0 then x else y) =
      ∏ _i ∈ Finset.univ.filter (fun i : Fin r ↦ γ i = 0), x :=
    Finset.prod_congr rfl fun _ hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  have hf : Finset.univ.filter (fun i : Fin r ↦ ¬γ i = 0) =
      Finset.univ.filter (fun i : Fin r ↦ γ i = 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    match h : γ i with
    | 0 => simp
    | 1 => simp
  have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ ¬γ i = 0), if γ i = 0 then x else y) =
      ∏ _i ∈ Finset.univ.filter (fun i : Fin r ↦ ¬γ i = 0), y :=
    Finset.prod_congr rfl fun _ hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  rw [h0, h1, Finset.prod_const, Finset.prod_const, card_filter_zero_eq_sub, hf]
  rfl

private lemma prod_linear_poly_eq_pow {E : Type*} [CommRing E] {r : ℕ}
    (g : Matrix (Fin 2) (Fin 2) E) (γ : Fin r → Fin 2) :
    (∏ i : Fin r, (Polynomial.C (g 0 (γ i)) * Polynomial.X + Polynomial.C (g 1 (γ i)))) =
      (Polynomial.C (g 0 0) * Polynomial.X + Polynomial.C (g 1 0)) ^
          (r - (multiIndexWeight γ).val) *
        (Polynomial.C (g 0 1) * Polynomial.X + Polynomial.C (g 1 1)) ^
          (multiIndexWeight γ).val := by
  rw [← prod_vec_eq_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  match γ i with
  | 0 => rfl
  | 1 => rfl

private lemma prod_linear_poly_coeff {E : Type*} [CommRing E] {r : ℕ}
    (g : Matrix (Fin 2) (Fin 2) E) (γ : Fin r → Fin 2) (j : Fin (r + 1)) :
    (∏ i : Fin r, (Polynomial.C (g 0 (γ i)) * Polynomial.X + Polynomial.C (g 1 (γ i)))).coeff
        (r - j.val) =
      ∑ β ∈ Finset.univ.filter (fun β : Fin r → Fin 2 ↦ multiIndexWeight β = j),
        ∏ i : Fin r, g (β i) (γ i) := by
  have hf : ∀ i : Fin r,
      Polynomial.C (g 0 (γ i)) * Polynomial.X + Polynomial.C (g 1 (γ i)) =
        ∑ b : Fin 2, (if b = 0 then Polynomial.C (g 0 (γ i)) * Polynomial.X
          else Polynomial.C (g 1 (γ i))) := fun _ ↦ by
    rw [Fin.sum_univ_two]
    simp
  simp_rw [hf]
  rw [Fintype.prod_sum]
  have hterm : ∀ β : Fin r → Fin 2,
      (∏ i : Fin r, (if β i = 0 then Polynomial.C (g 0 (γ i)) * Polynomial.X
        else Polynomial.C (g 1 (γ i)))) =
        Polynomial.C (∏ i : Fin r, g (β i) (γ i)) *
          Polynomial.X ^ (r - (multiIndexWeight β).val) := fun β ↦ by
    have hsp : ∀ i : Fin r,
        (if β i = 0 then Polynomial.C (g 0 (γ i)) * Polynomial.X else Polynomial.C (g 1 (γ i))) =
          Polynomial.C (g (β i) (γ i)) * Polynomial.X ^ (if β i = 0 then 1 else 0) := fun i ↦ by
      match h : β i with
      | 0 => simp
      | 1 => simp
    simp_rw [hsp]
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, ← Finset.card_filter,
      card_filter_zero_eq_sub]
  change Polynomial.lcoeff E (r - j.val) _ = _
  rw [map_sum]
  simp_rw [Polynomial.lcoeff_apply, hterm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hj : j.val ≤ r := Nat.le_of_lt_succ j.2
  have hb : (multiIndexWeight β).val ≤ r := Nat.le_of_lt_succ (multiIndexWeight β).2
  have heq : (r - j.val = r - (multiIndexWeight β).val) ↔ multiIndexWeight β = j := by
    rw [Fin.ext_iff]
    omega
  by_cases hβj : multiIndexWeight β = j
  · simp [hβj, heq.mpr hβj]
  · have hne : r - j.val ≠ r - (multiIndexWeight β).val := fun h ↦ hβj (heq.mp h)
    simp [hne, hβj]

/-- Evaluation of $\Phi_r(T)$ at $(x, y)$ coincides with contraction against
$(x, y)^{\otimes r}$. -/
theorem evalHomogPoly_symTensorHomogPolyEquiv {E : Type*} [Field E] [CharZero E] {r : ℕ}
    (T : SymTensorSubspace E r) (x y : E) :
    evalHomogPoly (symTensorHomogPolyEquiv E r T) (x, y) =
      ∑ α : Fin r → Fin 2, T.1 α * ∏ i : Fin r, if α i = 0 then x else y := by
  symm
  unfold evalHomogPoly
  rw [← Finset.sum_fiberwise_of_maps_to (g := multiIndexWeight) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc : (∑ α ∈ Finset.univ.filter (fun α : Fin r → Fin 2 ↦ multiIndexWeight α = j),
        T.1 α * ∏ i : Fin r, if α i = 0 then x else y) =
      ∑ _α ∈ Finset.univ.filter (fun α : Fin r → Fin 2 ↦ multiIndexWeight α = j),
        T.1 (canonMultiIndex j) * (x ^ (r - j.val) * y ^ j.val) :=
    Finset.sum_congr rfl fun α hα ↦ by
      rw [sym_tensor_eq_canon T α, prod_vec_eq_pow, (Finset.mem_filter.mp hα).2]
  rw [hc, Finset.sum_const, card_multiIndexWeight_eq, nsmul_eq_mul]
  dsimp [symTensorHomogPolyEquiv]
  ring

/-- `tensorMatAct g` preserves `SymTensorSubspace E r`. -/
theorem tensorMatAct_mem_symTensorSubspace {E : Type*} [Field E] [CharZero E] {r : ℕ}
    (g : Matrix (Fin 2) (Fin 2) E) (T : SymTensorSubspace E r) :
    tensorMatAct g T.1 ∈ SymTensorSubspace E r := by
  rw [mem_symTensorSubspace_iff]
  intro σ
  have hcomm : tensorMatAct g (untwistedPermAct σ T.1) = untwistedPermAct σ (tensorMatAct g T.1) :=
    LinearMap.congr_fun (tensorMatAct_comp_untwistedPermAct g σ) T.1
  rw [← hcomm, (mem_symTensorSubspace_iff T.1).mp T.2 σ]

/-- Exact $M_2(E)$-equivariance (hence $\mathrm{GL}_2(E)$-equivariance) of
`symTensorHomogPolyEquiv`. -/
theorem symTensorHomogPolyEquiv_matAct {E : Type*} [Field E] [CharZero E] {r : ℕ}
    (g : Matrix (Fin 2) (Fin 2) E) (T : SymTensorSubspace E r) :
    symTensorHomogPolyEquiv E r ⟨tensorMatAct g T.1, tensorMatAct_mem_symTensorSubspace g T⟩ =
      homogPolyMatAct g (symTensorHomogPolyEquiv E r T) := by
  funext j
  let gT : SymTensorSubspace E r := ⟨tensorMatAct g T.1, tensorMatAct_mem_symTensorSubspace g T⟩
  have hlhs : symTensorHomogPolyEquiv E r gT j =
      ∑ β ∈ Finset.univ.filter (fun β : Fin r → Fin 2 ↦ multiIndexWeight β = j), gT.1 β := by
    have hc : (∑ β ∈ Finset.univ.filter (fun β : Fin r → Fin 2 ↦ multiIndexWeight β = j), gT.1 β) =
        ∑ _β ∈ Finset.univ.filter (fun β : Fin r → Fin 2 ↦ multiIndexWeight β = j),
          gT.1 (canonMultiIndex j) :=
      Finset.sum_congr rfl fun β hβ ↦ by
        rw [sym_tensor_eq_canon gT β, (Finset.mem_filter.mp hβ).2]
    rw [hc, Finset.sum_const, card_multiIndexWeight_eq, nsmul_eq_mul]
    rfl
  have hrhs_poly :
      (∑ m : Fin (r + 1), Polynomial.C (symTensorHomogPolyEquiv E r T m) *
          (Polynomial.C (g 0 0) * Polynomial.X + Polynomial.C (g 1 0)) ^ (r - m.val) *
          (Polynomial.C (g 0 1) * Polynomial.X + Polynomial.C (g 1 1)) ^ m.val) =
        ∑ γ : Fin r → Fin 2, Polynomial.C (T.1 γ) *
          ∏ i : Fin r, (Polynomial.C (g 0 (γ i)) * Polynomial.X + Polynomial.C (g 1 (γ i))) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := multiIndexWeight) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hf : (∑ γ ∈ Finset.univ.filter (fun γ : Fin r → Fin 2 ↦ multiIndexWeight γ = m),
          Polynomial.C (T.1 γ) *
            ∏ i : Fin r, (Polynomial.C (g 0 (γ i)) * Polynomial.X + Polynomial.C (g 1 (γ i)))) =
        ∑ _γ ∈ Finset.univ.filter (fun γ : Fin r → Fin 2 ↦ multiIndexWeight γ = m),
          Polynomial.C (T.1 (canonMultiIndex m)) *
            ((Polynomial.C (g 0 0) * Polynomial.X + Polynomial.C (g 1 0)) ^ (r - m.val) *
              (Polynomial.C (g 0 1) * Polynomial.X + Polynomial.C (g 1 1)) ^ m.val) :=
      Finset.sum_congr rfl fun γ hγ ↦ by
        rw [sym_tensor_eq_canon T γ, prod_linear_poly_eq_pow, (Finset.mem_filter.mp hγ).2]
    rw [hf, Finset.sum_const, card_multiIndexWeight_eq, nsmul_eq_mul]
    dsimp [symTensorHomogPolyEquiv]
    rw [Polynomial.C_mul, map_natCast]
    ring
  change symTensorHomogPolyEquiv E r gT j = _
  unfold homogPolyMatAct
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [hlhs, hrhs_poly]
  change _ = Polynomial.lcoeff E (r - j.val) _
  rw [map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, prod_linear_poly_coeff, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Explicit $E$-linear direct-sum splitting $\mathcal{T}_r(E) \xrightarrow{\sim}
\mathrm{HomogSymPoly}_E(r) \times \ker(\mathrm{Sym}_r)$. -/
noncomputable def tensorSpace2DSplitEquiv (E : Type*) [Field E] [CharZero E] (r : ℕ) :
    TensorSpace2D E r ≃ₗ[E]
      HomogSymPoly E r × LinearMap.ker (symTensorMap (E := E) (r := r)) where
  toFun T :=
    (symTensorHomogPolyEquiv E r ⟨symTensorMap T, LinearMap.mem_range_self _ T⟩,
      ⟨T - symTensorMap T, by
        rw [LinearMap.mem_ker, map_sub]
        have hidem := LinearMap.congr_fun (symTensorMap_idem (E := E) (r := r)) T
        rw [LinearMap.comp_apply] at hidem
        rw [hidem, sub_self]⟩)
  invFun pair := (symTensorHomogPolyEquiv E r).symm pair.1 + pair.2.1
  left_inv T := by
    dsimp
    rw [(symTensorHomogPolyEquiv E r).symm_apply_apply]
    exact add_sub_cancel (symTensorMap T) T
  right_inv pair := by
    rcases pair with ⟨P, ⟨K, hK⟩⟩
    rw [LinearMap.mem_ker] at hK
    have hsym : symTensorMap (((symTensorHomogPolyEquiv E r).symm P).1 + K) =
        ((symTensorHomogPolyEquiv E r).symm P).1 := by
      rw [map_add, hK, add_zero]
      rcases ((symTensorHomogPolyEquiv E r).symm P).2 with ⟨S, hS⟩
      rw [← hS]
      exact LinearMap.congr_fun symTensorMap_idem S
    refine Prod.ext ?_ (Subtype.ext ?_)
    · dsimp
      rw [show (⟨symTensorMap (((symTensorHomogPolyEquiv E r).symm P).1 + K),
          LinearMap.mem_range_self _ _⟩ : SymTensorSubspace E r) =
            (symTensorHomogPolyEquiv E r).symm P from Subtype.ext hsym,
        (symTensorHomogPolyEquiv E r).apply_symm_apply]
    · dsimp
      rw [hsym, add_sub_cancel_left]
  map_add' T₁ T₂ := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · dsimp
      rw [show (⟨symTensorMap (T₁ + T₂), LinearMap.mem_range_self _ _⟩ : SymTensorSubspace E r) =
          ⟨symTensorMap T₁, LinearMap.mem_range_self _ _⟩ +
            ⟨symTensorMap T₂, LinearMap.mem_range_self _ _⟩ from
        Subtype.ext (map_add symTensorMap T₁ T₂), map_add]
    · dsimp
      rw [map_add]
      abel
  map_smul' c T := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · dsimp
      rw [show (⟨symTensorMap (c • T), LinearMap.mem_range_self _ _⟩ : SymTensorSubspace E r) =
          c • ⟨symTensorMap T, LinearMap.mem_range_self _ _⟩ from
        Subtype.ext (map_smul symTensorMap c T), map_smul]
    · dsimp
      rw [map_smul, smul_sub]

/-- $M_2(E)$-equivariance of the symmetric-polynomial projection of `tensorSpace2DSplitEquiv`. -/
theorem tensorSpace2DSplitEquiv_fst_matAct {E : Type*} [Field E] [CharZero E] {r : ℕ}
    (g : Matrix (Fin 2) (Fin 2) E) (T : TensorSpace2D E r) :
    (tensorSpace2DSplitEquiv E r (tensorMatAct g T)).1 =
      homogPolyMatAct g (tensorSpace2DSplitEquiv E r T).1 := by
  let ST : SymTensorSubspace E r := ⟨symTensorMap T, LinearMap.mem_range_self _ T⟩
  let gST : SymTensorSubspace E r :=
    ⟨symTensorMap (tensorMatAct g T), LinearMap.mem_range_self _ _⟩
  have hcomm : gST.1 = tensorMatAct g ST.1 :=
    (LinearMap.congr_fun (tensorMatAct_comp_symTensorMap r g) T).symm
  have hsub : gST = ⟨tensorMatAct g ST.1, tensorMatAct_mem_symTensorSubspace g ST⟩ :=
    Subtype.ext hcomm
  change symTensorHomogPolyEquiv E r gST = homogPolyMatAct g (symTensorHomogPolyEquiv E r ST)
  rw [hsub, symTensorHomogPolyEquiv_matAct]

/-- The homogeneous symmetric-power space `HomogSymPoly E r` has exact dimension $r + 1$. -/
theorem finrank_homogSymPoly (E : Type*) [Field E] (r : ℕ) :
    Module.finrank E (HomogSymPoly E r) = r + 1 := by
  rw [Module.finrank_pi, Fintype.card_fin]

/-- The symmetric $r$-tensor subspace `SymTensorSubspace E r` has exact dimension $r + 1$. -/
theorem finrank_symTensorSubspace (E : Type*) [Field E] [CharZero E] (r : ℕ) :
    Module.finrank E (SymTensorSubspace E r) = r + 1 := by
  rw [LinearEquiv.finrank_eq (symTensorHomogPolyEquiv E r), finrank_homogSymPoly]

/-- Scholl's modular symmetric-power coefficient space $\mathrm{Sym}^{k-2}(E^2)$ for weight
$k \ge 2$ has exact rank $k - 1$ (Scholl 1990, Theorem 1.2.1). -/
theorem finrank_modularSymWeight (E : Type*) [Field E] {k : ℕ} (hk : 2 ≤ k) :
    Module.finrank E (HomogSymPoly E (k - 2)) = k - 1 := by
  rw [finrank_homogSymPoly]
  omega

/-- Weight $k = 2$ ($r = 0$): `homogPolyMatAct g` is the identity on `HomogSymPoly E 0`. -/
theorem homogPolyMatAct_weight_two {E : Type*} [CommRing E]
    (g : Matrix (Fin 2) (Fin 2) E) (P : HomogSymPoly E 0) : homogPolyMatAct g P = P := by
  funext j
  rw [show j = 0 from Fin.ext (by omega)]
  unfold homogPolyMatAct
  simp

/-- Weight $k = 3$ ($r = 1$): standard $2$-dimensional action of $g \in M_2(E)$. -/
theorem homogPolyMatAct_weight_three {E : Type*} [CommRing E]
    (g : Matrix (Fin 2) (Fin 2) E) (P : HomogSymPoly E 1) :
    homogPolyMatAct g P 0 = g 0 0 * P 0 + g 0 1 * P 1 ∧
      homogPolyMatAct g P 1 = g 1 0 * P 0 + g 1 1 * P 1 := by
  have hpoly : (∑ m : Fin 2, Polynomial.C (P m) *
        (Polynomial.C (g 0 0) * Polynomial.X + Polynomial.C (g 1 0)) ^ (1 - m.val) *
        (Polynomial.C (g 0 1) * Polynomial.X + Polynomial.C (g 1 1)) ^ m.val) =
      Polynomial.C (g 0 0 * P 0 + g 0 1 * P 1) * Polynomial.X +
        Polynomial.C (g 1 0 * P 0 + g 1 1 * P 1) := by
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one,
      map_add, map_mul]
    ring
  unfold homogPolyMatAct
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [hpoly]
  simp

/-- Weight $k = 4$ ($r = 2$): explicit $\mathrm{Sym}^2$ formulas of `homogPolyMatAct g`. -/
theorem homogPolyMatAct_weight_four {E : Type*} [CommRing E]
    (g : Matrix (Fin 2) (Fin 2) E) (P : HomogSymPoly E 2) :
    homogPolyMatAct g P 0 = g 0 0 ^ 2 * P 0 + g 0 0 * g 0 1 * P 1 + g 0 1 ^ 2 * P 2 ∧
      homogPolyMatAct g P 1 =
        2 * g 0 0 * g 1 0 * P 0 + (g 0 0 * g 1 1 + g 0 1 * g 1 0) * P 1 +
          2 * g 0 1 * g 1 1 * P 2 ∧
      homogPolyMatAct g P 2 = g 1 0 ^ 2 * P 0 + g 1 0 * g 1 1 * P 1 + g 1 1 ^ 2 * P 2 := by
  let a2 := g 0 0 ^ 2 * P 0 + g 0 0 * g 0 1 * P 1 + g 0 1 ^ 2 * P 2
  let a1 := 2 * g 0 0 * g 1 0 * P 0 + (g 0 0 * g 1 1 + g 0 1 * g 1 0) * P 1 +
    2 * g 0 1 * g 1 1 * P 2
  let a0 := g 1 0 ^ 2 * P 0 + g 1 0 * g 1 1 * P 1 + g 1 1 ^ 2 * P 2
  have hpoly : (∑ m : Fin 3, Polynomial.C (P m) *
        (Polynomial.C (g 0 0) * Polynomial.X + Polynomial.C (g 1 0)) ^ (2 - m.val) *
        (Polynomial.C (g 0 1) * Polynomial.X + Polynomial.C (g 1 1)) ^ m.val) =
      Polynomial.C a2 * Polynomial.X ^ 2 + Polynomial.C a1 * Polynomial.X + Polynomial.C a0 := by
    dsimp only [a2, a1, a0]
    rw [Fin.sum_univ_three]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero, Nat.reduceSub,
      pow_zero, pow_one, map_add, map_mul, map_pow, map_ofNat]
    ring
  unfold homogPolyMatAct
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [hpoly]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero, Nat.reduceSub,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C_zero, Polynomial.coeff_C_succ, Nat.reduceEqDiff, ↓reduceIte, mul_one,
    mul_zero, add_zero, zero_add, one_ne_zero, OfNat.one_ne_ofNat]
  exact ⟨rfl, rfl, rfl⟩

/-- Trace of the weight-$4$ symmetric-square action equals $(\mathrm{tr}\,g)^2 - \det(g)$. -/
theorem trace_homogPolyMatAct_weight_four {E : Type*} [CommRing E]
    (g : Matrix (Fin 2) (Fin 2) E) :
    LinearMap.trace E (HomogSymPoly E 2) (homogPolyMatAct g) = g.trace ^ 2 - g.det := by
  let b : Module.Basis (Fin 3) E (HomogSymPoly E 2) := Pi.basisFun E (Fin 3)
  rw [LinearMap.trace_eq_matrix_trace E b (homogPolyMatAct g)]
  conv_lhs => unfold Matrix.trace Matrix.diag
  rw [Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.det_fin_two]
  have h0 := (homogPolyMatAct_weight_four g (b 0)).1
  have h1 := (homogPolyMatAct_weight_four g (b 1)).2.1
  have h2 := (homogPolyMatAct_weight_four g (b 2)).2.2
  simp only [b, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr, Fin.isValue]
    at h0 h1 h2 ⊢
  rw [h0, h1, h2]
  simp
  ring

end SymmetricPower

/-! ### 3. Small-Characteristic Sharpness for $p \le k - 2$ -/

section SmallPrimeSharpness

/-- Sharpness at $k = 4, r = 2$ over $\mathbb{F}_2$: $(4 - 2)! = 2 = 0$ in `ZMod 2` is not a
unit. -/
theorem not_isUnit_factorial_two_zmod_two :
    (Nat.factorial 2 : ZMod 2) = 0 ∧ ¬IsUnit (Nat.factorial 2 : ZMod 2) := by
  have hzero : (Nat.factorial 2 : ZMod 2) = 0 := by decide
  exact ⟨hzero, hzero ▸ not_isUnit_zero⟩

/-- Over $\mathbb{F}_2$ ($k = 4, r = 2$), the unnormalized $S_2$-symmetrizer annihilates
$e_0 \otimes e_0 \in \mathcal{T}_2(\mathbb{Z}/2\mathbb{Z})$. -/
theorem unnormalizedSym_eq_zero_on_diag_mod_two :
    let e00 : TensorSpace2D (ZMod 2) 2 := fun α ↦ if α = (fun _ ↦ 0) then 1 else 0
    (∑ σ : Equiv.Perm (Fin 2), untwistedPermAct σ e00) = 0 := by
  intro e00
  funext α
  rw [Finset.sum_apply, Pi.zero_apply]
  have hfix : ∀ σ : Equiv.Perm (Fin 2), untwistedPermAct σ e00 α = e00 α := fun σ ↦ by
    have hiff : (α ∘ σ = fun _ ↦ 0) ↔ α = fun _ ↦ 0 :=
      ⟨fun h ↦ funext fun i ↦ by simpa [Function.comp] using congrFun h (σ⁻¹ i),
        fun h ↦ funext fun i ↦ by simpa [Function.comp] using congrFun h (σ i)⟩
    dsimp [untwistedPermAct, e00]
    simp [hiff]
  simp_rw [hfix]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    show (Nat.factorial 2 : ZMod 2) = 0 by decide, zero_mul]

/-- General small-prime sharpness: whenever $p$ is prime and $p \le k - 2$, $(k - 2)! = 0$ in
`ZMod p` and fails to be a unit. -/
theorem not_isUnit_factorial_weight_sub_two_of_prime_le {p k : ℕ} [Fact (Nat.Prime p)]
    (hpk : p ≤ k - 2) :
    (Nat.factorial (k - 2) : ZMod p) = 0 ∧ ¬IsUnit (Nat.factorial (k - 2) : ZMod p) := by
  have hzero : (Nat.factorial (k - 2) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff (Nat.factorial (k - 2)) p).mpr
      (Nat.dvd_factorial (Fact.out : Nat.Prime p).pos hpk)
  exact ⟨hzero, hzero ▸ not_isUnit_zero⟩

private lemma prime_dvd_factorial_iff {p : ℕ} (hp : Nat.Prime p) :
    ∀ n : ℕ, p ∣ Nat.factorial n ↔ p ≤ n
  | 0 =>
    ⟨fun h ↦ False.elim (hp.ne_one (Nat.dvd_one.mp h)),
      fun h ↦ False.elim (Nat.not_le_of_gt hp.pos h)⟩
  | n + 1 =>
    ⟨fun h ↦ by
      rw [Nat.factorial_succ] at h
      rcases hp.dvd_mul.mp h with h1 | h2
      · exact Nat.le_of_dvd (Nat.succ_pos n) h1
      · exact Nat.le_succ_of_le ((prime_dvd_factorial_iff hp n).mp h2),
      Nat.dvd_factorial hp.pos⟩

/-- Exact Fontaine–Lafaille prime criterion: $(k - 2)!$ is a unit in `ZMod p` iff $p > k - 2$. -/
theorem isUnit_factorial_weight_sub_two_zmod_iff {p k : ℕ} [Fact (Nat.Prime p)] :
    IsUnit (Nat.factorial (k - 2) : ZMod p) ↔ k - 2 < p := by
  rw [isUnit_iff_ne_zero, ne_eq, ZMod.natCast_eq_zero_iff,
    prime_dvd_factorial_iff (Fact.out : Nat.Prime p)]
  omega

end SmallPrimeSharpness

end NumberTheory.IwasawaTheory.KatoZeta

end
