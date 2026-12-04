module

public import PaperLib.NumberTheory.Kloosterman.Defs

import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
import TauCeti.NumberTheory.GaussSum.Basic
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Deligne–Mordell Hyper-Kloosterman Sums and Gauss-Sum Plancherel Theory

Canonical polymorphic theory of $k$-dimensional hyper-Kloosterman sums
$\mathrm{Kl}_k(\psi; c) = \sum_{u_1 \cdots u_k = c} \psi(u_1 + \dots + u_k)$ over commutative
rings with finite unit group and finite fields:
- the multiplicative torus fiber `Units.hyperbolaFinset k c`, its coordinate-permutation stability,
  inductive decomposition, and exact cardinality $|R^\times|^{k-1}$ ($k \ge 1$);
- `AddChar.hyperKloostermanSum`, low-dimensional specializations ($k = 0, 1, 2$, identifying
  $\mathrm{Kl}_2(\psi; c) = K(\psi; 1, c)$), coordinate-permutation invariance, functorial ring
  transport, complex conjugation, inductive multiplicative convolution, and product-ring
  multiplicativity;
- finite-field multiplicative Mellin transform $\sum_x \chi(x)\,\mathrm{Kl}_k(\psi; x) =
  g(\chi, \psi)^k$, Fourier inversion, Plancherel second-moment identity
  $(|F| - 1) \sum_{c \in F^\times} \|\mathrm{Kl}_k(\psi; c)\|^2 = (|F| - 2)|F|^k + 1$,
  root-mean-square bounds, and Mordell's individual bound
  $\|\mathrm{Kl}_k(\psi; c)\| \le |F|^{(k+1)/2} / \sqrt{|F| - 1}$.

## Main declarations

- `Units.hyperbolaFinset`, `Units.hyperbolaFinset_def`, `Units.mem_hyperbolaFinset`,
  `Units.comp_perm_mem_hyperbolaFinset_iff`, `Units.map_perm_hyperbolaFinset`,
  `Units.card_hyperbolaFinset`: $(k - 1)$-dimensional multiplicative hyperbola fiber in
  $(R^\times)^k$.
- `AddChar.hyperKloostermanSum`, `AddChar.hyperKloostermanSum_def`,
  `AddChar.hyperKloostermanSum_zero`, `AddChar.hyperKloostermanSum_one`,
  `AddChar.hyperKloostermanSum_two`, `AddChar.hyperKloostermanSum_one_left`,
  `AddChar.hyperKloostermanSum_eq_sum_comp_perm`, `AddChar.hyperKloostermanSum_ringEquiv`,
  `RingHom.map_hyperKloostermanSum`, `AddChar.star_hyperKloostermanSum`: polymorphic
  hyper-Kloosterman sums, low-dimensional evaluations, and functoriality.
- `AddChar.hyperKloostermanSum_succ`, `AddChar.hyperKloostermanSum_prod`,
  `AddChar.sum_mulChar_mul_hyperKloostermanSum_eq_gaussSum_pow`,
  `AddChar.card_sub_one_mul_hyperKloostermanSum_eq_sum_gaussSum_pow`,
  `AddChar.card_sub_one_mul_hyperKloostermanSum_eq_neg_one_pow_add`,
  `AddChar.card_sub_one_mul_sum_norm_hyperKloostermanSum_sq`,
  `AddChar.sqrt_avg_norm_hyperKloostermanSum_sq_eq`,
  `AddChar.sqrt_avg_norm_hyperKloostermanSum_sq_le`,
  `AddChar.sqrt_avg_norm_hyperKloostermanSum_sq_lt`,
  `AddChar.norm_hyperKloostermanSum_le_sqrt_div`,
  `AddChar.norm_hyperKloostermanSum_le_rpow`: multiplicative convolution, product-ring
  multiplicativity, Mellin–Gauss Fourier identities, exact Parseval formula, root-mean-square
  bounds, and Mordell's bound.
-/

public section

open Finset

/-! ### 1. Multiplicative hyperbola fibers -/

section HyperbolaFinset

variable {R : Type*} [CommRing R] [Fintype Rˣ] [DecidableEq Rˣ]

/-- Multiplicative hyperbola fiber $\{u \in (R^\times)^k : \prod_{i=1}^k u_i = c\}$ over a
commutative ring $R$ with finite unit group. -/
def Units.hyperbolaFinset (k : ℕ) (c : Rˣ) : Finset (Fin k → Rˣ) :=
  univ.filter fun u : Fin k → Rˣ ↦ ∏ i, u i = c

/-- Defining filter characterization of `Units.hyperbolaFinset`. -/
theorem Units.hyperbolaFinset_def (k : ℕ) (c : Rˣ) :
    Units.hyperbolaFinset k c = univ.filter fun u : Fin k → Rˣ ↦ ∏ i, u i = c := by rfl

/-- Membership criterion for `Units.hyperbolaFinset k c`: a $k$-tuple of units belongs if and only
if the product of its entries equals $c$. -/
@[simp, grind =] theorem Units.mem_hyperbolaFinset {k : ℕ} {c : Rˣ} {u : Fin k → Rˣ} :
    u ∈ Units.hyperbolaFinset k c ↔ ∏ i, u i = c := by
  simp only [Units.hyperbolaFinset_def, mem_filter, mem_univ, true_and]

/-- Coordinate-permutation invariance of membership in `Units.hyperbolaFinset`. -/
theorem Units.comp_perm_mem_hyperbolaFinset_iff {k : ℕ} {c : Rˣ}
    (σ : Equiv.Perm (Fin k)) {u : Fin k → Rˣ} :
    (u ∘ σ) ∈ Units.hyperbolaFinset k c ↔ u ∈ Units.hyperbolaFinset k c := by
  simp only [Units.mem_hyperbolaFinset, Function.comp_apply, Equiv.prod_comp σ]

/-- Precomposition by a coordinate permutation maps `Units.hyperbolaFinset k c` onto itself. -/
theorem Units.map_perm_hyperbolaFinset {k : ℕ} (c : Rˣ) (σ : Equiv.Perm (Fin k)) :
    (Units.hyperbolaFinset k c).map (Equiv.arrowCongr σ (Equiv.refl Rˣ)).toEmbedding =
      Units.hyperbolaFinset k c := by
  ext u
  rw [mem_map_equiv]
  have hsymm : (Equiv.arrowCongr σ (Equiv.refl Rˣ)).symm u = u ∘ σ := by
    ext i; simp only [Equiv.arrowCongr_symm, Equiv.refl_symm, Equiv.arrowCongr_apply,
      Equiv.refl_apply, Equiv.symm_symm, Function.comp_apply]
  rw [hsymm]
  exact Units.comp_perm_mem_hyperbolaFinset_iff σ

private lemma card_hyperbolaFinset_succ (k : ℕ) (c : Rˣ) :
    #(Units.hyperbolaFinset (k + 1) c) =
      ∑ u : Rˣ, #(Units.hyperbolaFinset k (c * u⁻¹)) := by
  rw [← card_sigma]
  refine card_bij
    (fun (v : Fin (k + 1) → Rˣ) _ ↦ ⟨v (Fin.last k), Fin.init v⟩)
    (fun v hv ↦ ?_) (fun v₁ _ v₂ _ h ↦ ?_) (fun ⟨u, w⟩ hw ↦ ?_)
  · rw [mem_sigma, Units.mem_hyperbolaFinset]
    rw [Units.mem_hyperbolaFinset, Fin.prod_univ_castSucc] at hv
    exact ⟨mem_univ _, eq_mul_inv_of_mul_eq hv⟩
  · injection h with hlast hinit
    exact funext (Fin.lastCases hlast fun j ↦ congrFun hinit j)
  · rw [mem_sigma, Units.mem_hyperbolaFinset] at hw
    let v : Fin (k + 1) → Rˣ := Fin.snoc w u
    refine ⟨v, ?_, ?_⟩
    · rw [Units.mem_hyperbolaFinset, Fin.prod_univ_castSucc]
      simp only [v, Fin.snoc_castSucc, Fin.snoc_last]
      rw [hw.2, inv_mul_cancel_right]
    · refine Sigma.ext (by simp [v]) (heq_of_eq ?_)
      ext j; simp [v, Fin.init]

/-- For $k \ge 1$, the multiplicative hyperbola fiber `Units.hyperbolaFinset k c` has cardinality
$|R^\times|^{k - 1}$. -/
theorem Units.card_hyperbolaFinset {k : ℕ} (hk : 1 ≤ k) (c : Rˣ) :
    #(Units.hyperbolaFinset k c) = Fintype.card Rˣ ^ (k - 1) := by
  induction k, hk using Nat.le_induction generalizing c with
  | base =>
    rw [Nat.sub_self, pow_zero]
    have h1 : Units.hyperbolaFinset 1 c = {fun _ ↦ c} := by
      ext u; simp [Units.mem_hyperbolaFinset, funext_iff, Fin.forall_fin_one]
    rw [h1, card_singleton]
  | succ m hm ih =>
    rw [card_hyperbolaFinset_succ, Nat.add_sub_cancel]
    simp_rw [ih]
    rw [sum_const, card_univ, Nat.nsmul_eq_mul]
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ']

end HyperbolaFinset

/-! ### 2. Hyper-Kloosterman sums, low-dimensional specializations, and symmetries -/

namespace AddChar

section DefsAndSpecializations

variable {R S : Type*} [CommRing R] [Fintype Rˣ] [CommSemiring S]

/-- Polymorphic $k$-dimensional hyper-Kloosterman sum
$\mathrm{Kl}_k(\psi; c) = \sum_{u \in (R^\times)^k,\, u_1 \cdots u_k = c} \psi(u_1 + \dots + u_k)$
over a commutative ring $R$ with finite unit group. -/
noncomputable def hyperKloostermanSum (ψ : AddChar R S) (k : ℕ) (c : Rˣ) : S := by
  classical exact ∑ u ∈ Units.hyperbolaFinset k c, ψ (∑ i, (u i : R))

/-- Defining sum expansion of `AddChar.hyperKloostermanSum` over `Units.hyperbolaFinset k c`. -/
theorem hyperKloostermanSum_def [DecidableEq Rˣ] (ψ : AddChar R S) (k : ℕ) (c : Rˣ) :
    hyperKloostermanSum ψ k c = ∑ u ∈ Units.hyperbolaFinset k c, ψ (∑ i, (u i : R)) := by
  simp only [hyperKloostermanSum, Units.hyperbolaFinset_def]
  congr 1; ext u; simp only [mem_filter, mem_univ, true_and]

/-- Zero-dimensional evaluation $\mathrm{Kl}_0(\psi; c) = \mathbf{1}_{c = 1}$. -/
@[simp, grind =] theorem hyperKloostermanSum_zero [DecidableEq Rˣ] (ψ : AddChar R S) (c : Rˣ) :
    hyperKloostermanSum ψ 0 c = if c = 1 then 1 else 0 := by
  rw [hyperKloostermanSum_def]
  by_cases hc : c = 1
  · subst hc
    have h1 : Units.hyperbolaFinset 0 (1 : Rˣ) = {Fin.elim0} := by
      ext u; simp [Units.mem_hyperbolaFinset, Subsingleton.elim u Fin.elim0]
    rw [h1, sum_singleton, Fintype.sum_empty, ψ.map_zero_eq_one, ite_eq_left rfl]
  · have hemp : Units.hyperbolaFinset 0 c = ∅ := by
      ext u; simp [Units.mem_hyperbolaFinset, Ne.symm hc]
    rw [hemp, sum_empty, ite_eq_right hc]

/-- One-dimensional evaluation $\mathrm{Kl}_1(\psi; c) = \psi(c)$. -/
@[simp, grind =] theorem hyperKloostermanSum_one (ψ : AddChar R S) (c : Rˣ) :
    hyperKloostermanSum ψ 1 c = ψ (c : R) := by
  classical
  rw [hyperKloostermanSum_def]
  have h1 : Units.hyperbolaFinset 1 c = {fun _ ↦ c} := by
    ext u; simp [Units.mem_hyperbolaFinset, funext_iff, Fin.forall_fin_one]
  rw [h1, sum_singleton, Fintype.sum_unique]

/-- Two-dimensional specialization $\mathrm{Kl}_2(\psi; c) = K(\psi; 1, c)$ identifying the
$2$-dimensional hyper-Kloosterman sum with the untwisted Kloosterman sum `AddChar.kloostermanSum`.
-/
theorem hyperKloostermanSum_two (ψ : AddChar R S) (c : Rˣ) :
    hyperKloostermanSum ψ 2 c = kloostermanSum ψ 1 (c : R) := by
  classical
  rw [hyperKloostermanSum_def, kloostermanSum_def]
  refine sum_bij (fun v _ ↦ v 0) (fun _ _ ↦ mem_univ _) (fun v₁ hv₁ v₂ hv₂ h0 ↦ ?_)
    (fun u _ ↦ ?_) (fun v hv ↦ ?_)
  · rw [Units.mem_hyperbolaFinset, Fin.prod_univ_two] at hv₁ hv₂
    have h1 : v₁ 1 = v₂ 1 := mul_left_cancel (h0 ▸ hv₁.trans hv₂.symm)
    refine funext fun i ↦ ?_
    fin_cases i
    · exact h0
    · exact h1
  · refine ⟨![u, c * u⁻¹], ?_, rfl⟩
    rw [Units.mem_hyperbolaFinset, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_comm u (c * u⁻¹), inv_mul_cancel_right]
  · rw [Units.mem_hyperbolaFinset, Fin.prod_univ_two] at hv
    have hv1 : v 1 = c * (v 0)⁻¹ := eq_mul_inv_of_mul_eq (mul_comm (v 0) (v 1) ▸ hv)
    rw [Fin.sum_univ_two, hv1, one_mul, Units.val_mul]

/-- With trivial additive character $1$ and $k \ge 1$, `AddChar.hyperKloostermanSum` equals
$|R^\times|^{k - 1}$. -/
@[simp, grind =] theorem hyperKloostermanSum_one_left {k : ℕ} (hk : 1 ≤ k) (c : Rˣ) :
    hyperKloostermanSum (1 : AddChar R S) k c = (Fintype.card Rˣ : S) ^ (k - 1) := by
  classical
  rw [hyperKloostermanSum_def]
  simp only [one_apply, sum_const, Units.card_hyperbolaFinset hk, nsmul_one, Nat.cast_pow]

/-- Coordinate-permutation symmetry of the hyper-Kloosterman summand: for any permutation
$\sigma \in \mathfrak{S}_k$, reindexing $u \mapsto u \circ \sigma$ preserves both
`Units.hyperbolaFinset k c` and the additive phase $\psi(\sum_i u_i)$. -/
theorem hyperKloostermanSum_eq_sum_comp_perm [DecidableEq Rˣ] (ψ : AddChar R S) {k : ℕ}
    (σ : Equiv.Perm (Fin k)) (c : Rˣ) :
    hyperKloostermanSum ψ k c =
      ∑ u ∈ Units.hyperbolaFinset k c, ψ (∑ i, ((u (σ i) : Rˣ) : R)) := by
  rw [hyperKloostermanSum_def]
  exact sum_congr rfl fun u _ ↦ congrArg ψ (Equiv.sum_comp σ (fun i ↦ (u i : R))).symm

/-- Ring-isomorphism invariance of `AddChar.hyperKloostermanSum` along $e : R_1 \simeq+* R_2$. -/
theorem hyperKloostermanSum_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [Fintype R₁ˣ] [Fintype R₂ˣ] (e : R₁ ≃+* R₂) (ψ : AddChar R₂ S) (k : ℕ) (c : R₁ˣ) :
    hyperKloostermanSum (ψ.compAddMonoidHom e.toAddMonoidHom) k c =
      hyperKloostermanSum ψ k (Units.mapEquiv e.toMulEquiv c) := by
  classical
  rw [hyperKloostermanSum_def, hyperKloostermanSum_def]
  let eu : R₁ˣ ≃* R₂ˣ := Units.mapEquiv e.toMulEquiv
  refine sum_bij (fun u _ i ↦ eu (u i)) (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_)
    (fun v hv ↦ ?_) (fun u _ ↦ ?_)
  · rw [Units.mem_hyperbolaFinset] at hu ⊢
    rw [← map_prod eu, hu]
  · exact funext fun i ↦ eu.injective (congrFun h i)
  · rw [Units.mem_hyperbolaFinset] at hv
    refine ⟨fun i ↦ eu.symm (v i), ?_, funext fun i ↦ eu.apply_symm_apply (v i)⟩
    rw [Units.mem_hyperbolaFinset]
    apply eu.injective
    rw [map_prod eu]
    simp only [MulEquiv.apply_symm_apply]
    exact hv
  · simp only [compAddMonoidHom_apply]
    have he (x : R₁) : e.toAddMonoidHom x = e x := rfl
    have heu (x : R₁ˣ) : ((eu x : R₂ˣ) : R₂) = e (x : R₁) := rfl
    rw [he, map_sum]
    exact congrArg ψ (sum_congr rfl fun i _ ↦ (heu (u i)).symm)

/-- Mapping `AddChar.hyperKloostermanSum` along a ring homomorphism $f : S_1 \to+* S_2$ of the
target coefficients. -/
theorem _root_.RingHom.map_hyperKloostermanSum {S₁ S₂ : Type*} [CommSemiring S₁] [CommSemiring S₂]
    (f : S₁ →+* S₂) (ψ : AddChar R S₁) (k : ℕ) (c : Rˣ) :
    f (hyperKloostermanSum ψ k c) = hyperKloostermanSum (f.toMonoidHom.compAddChar ψ) k c := by
  classical simp [hyperKloostermanSum_def, map_sum]

/-- Complex conjugation of `AddChar.hyperKloostermanSum` when $\psi$ takes values on the unit
circle: $\overline{\mathrm{Kl}_k(\psi; c)} = \mathrm{Kl}_k(\psi^{-1}; c)$. -/
theorem star_hyperKloostermanSum_of_norm_eq_one {ψ : AddChar R ℂ} (hψ : ∀ x : R, ‖ψ x‖ = 1)
    (k : ℕ) (c : Rˣ) :
    star (hyperKloostermanSum ψ k c) = hyperKloostermanSum ψ⁻¹ k c := by
  classical
  have hψinv (x : R) : star (ψ x) = ψ⁻¹ x := by
    rw [RCLike.star_def, ← Complex.inv_eq_conj (hψ x), inv_apply, ψ.map_neg_eq_inv]
  rw [hyperKloostermanSum_def, hyperKloostermanSum_def, star_sum]
  exact sum_congr rfl fun _ _ ↦ hψinv _

/-- Complex conjugation of `AddChar.hyperKloostermanSum` over a finite commutative ring:
$\overline{\mathrm{Kl}_k(\psi; c)} = \mathrm{Kl}_k(\psi^{-1}; c)$. -/
theorem star_hyperKloostermanSum [Finite R] (ψ : AddChar R ℂ) (k : ℕ) (c : Rˣ) :
    star (hyperKloostermanSum ψ k c) = hyperKloostermanSum ψ⁻¹ k c :=
  star_hyperKloostermanSum_of_norm_eq_one ψ.norm_apply k c

end DefsAndSpecializations

/-! ### 3. Convolution, product-ring multiplicativity, Mellin–Gauss transform, and Mordell bound -/

section ConvolutionAndProd

/-- **Inductive multiplicative convolution**: for every $k \in \mathbb{N}$ and $c \in R^\times$,
$\mathrm{Kl}_{k+1}(\psi; c) = \sum_{u \in R^\times} \mathrm{Kl}_k(\psi; c u^{-1})\,\psi(u)$. -/
theorem hyperKloostermanSum_succ {R S : Type*} [CommRing R] [Fintype Rˣ] [CommSemiring S]
    (ψ : AddChar R S) (k : ℕ) (c : Rˣ) :
    hyperKloostermanSum ψ (k + 1) c =
      ∑ u : Rˣ, hyperKloostermanSum ψ k (c * u⁻¹) * ψ (u : R) := by
  classical
  simp_rw [hyperKloostermanSum_def, sum_mul]
  have hsig :
      (∑ u : Rˣ, ∑ w ∈ Units.hyperbolaFinset k (c * u⁻¹), ψ (∑ i, (w i : R)) * ψ (u : R)) =
      ∑ p ∈ univ.sigma (fun u : Rˣ ↦ Units.hyperbolaFinset k (c * u⁻¹)),
        ψ (∑ i, (p.2 i : R)) * ψ (p.1 : R) :=
    (sum_sigma univ (fun u : Rˣ ↦ Units.hyperbolaFinset k (c * u⁻¹))
      (fun p ↦ ψ (∑ i, (p.2 i : R)) * ψ (p.1 : R))).symm
  rw [hsig]
  refine sum_bij
    (fun (v : Fin (k + 1) → Rˣ) _ ↦ ⟨v (Fin.last k), Fin.init v⟩)
    (fun v hv ↦ ?_) (fun v₁ _ v₂ _ h ↦ ?_) (fun ⟨u, w⟩ hw ↦ ?_) (fun v _ ↦ ?_)
  · rw [mem_sigma, Units.mem_hyperbolaFinset]
    rw [Units.mem_hyperbolaFinset, Fin.prod_univ_castSucc] at hv
    exact ⟨mem_univ _, eq_mul_inv_of_mul_eq hv⟩
  · injection h with hlast hinit
    exact funext (Fin.lastCases hlast fun j ↦ congrFun hinit j)
  · rw [mem_sigma, Units.mem_hyperbolaFinset] at hw
    let v : Fin (k + 1) → Rˣ := Fin.snoc w u
    refine ⟨v, ?_, ?_⟩
    · rw [Units.mem_hyperbolaFinset, Fin.prod_univ_castSucc]
      simp only [v, Fin.snoc_castSucc, Fin.snoc_last]
      rw [hw.2, inv_mul_cancel_right]
    · refine Sigma.ext (by simp [v]) (heq_of_eq ?_)
      ext j; simp [v, Fin.init]
  · rw [Fin.sum_univ_castSucc, ψ.map_add_eq_mul]; rfl

/-- **Product-ring multiplicativity of `AddChar.hyperKloostermanSum`** along `R₁ × R₂`. -/
theorem hyperKloostermanSum_prod {R₁ R₂ S : Type*} [CommRing R₁] [CommRing R₂]
    [Fintype R₁ˣ] [Fintype R₂ˣ] [Fintype (R₁ × R₂)ˣ] [CommSemiring S]
    (ψ₁ : AddChar R₁ S) (ψ₂ : AddChar R₂ S) (k : ℕ) (c : (R₁ × R₂)ˣ) :
    hyperKloostermanSum
        (ψ₁.compAddMonoidHom (AddMonoidHom.fst R₁ R₂) *
          ψ₂.compAddMonoidHom (AddMonoidHom.snd R₁ R₂)) k c =
      hyperKloostermanSum ψ₁ k (MulEquiv.prodUnits c).1 *
        hyperKloostermanSum ψ₂ k (MulEquiv.prodUnits c).2 := by
  classical
  rw [hyperKloostermanSum_def, hyperKloostermanSum_def, hyperKloostermanSum_def,
    sum_mul_sum, ← sum_product']
  refine sum_bij
    (fun (u : Fin k → (R₁ × R₂)ˣ) _ ↦
      (fun i ↦ (MulEquiv.prodUnits (u i)).1, fun i ↦ (MulEquiv.prodUnits (u i)).2))
    (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_) (fun ⟨u₁, u₂⟩ hu ↦ ?_) (fun u _ ↦ ?_)
  · rw [mem_product, Units.mem_hyperbolaFinset, Units.mem_hyperbolaFinset]
    rw [Units.mem_hyperbolaFinset] at hu
    have hmap := map_prod MulEquiv.prodUnits u univ
    rw [hu] at hmap
    rw [← Prod.fst_prod, ← Prod.snd_prod]
    exact ⟨(congrArg Prod.fst hmap).symm, (congrArg Prod.snd hmap).symm⟩
  · exact funext fun i ↦ MulEquiv.prodUnits.injective
      (Prod.ext (congrFun (Prod.mk.inj h).1 i) (congrFun (Prod.mk.inj h).2 i))
  · rw [mem_product, Units.mem_hyperbolaFinset, Units.mem_hyperbolaFinset] at hu
    refine ⟨fun i ↦ MulEquiv.prodUnits.symm (u₁ i, u₂ i), ?_, ?_⟩
    · rw [Units.mem_hyperbolaFinset]
      apply MulEquiv.prodUnits.injective
      rw [map_prod]
      simp only [MulEquiv.apply_symm_apply]
      exact Prod.ext (by rw [Prod.fst_prod, hu.1]) (by rw [Prod.snd_prod, hu.2])
    · simp only [MulEquiv.apply_symm_apply]
  · simp only [FunLike.coe_mul, Pi.mul_apply, compAddMonoidHom_apply,
      AddMonoidHom.coe_fst, AddMonoidHom.coe_snd, Prod.fst_sum, Prod.snd_sum]
    rfl

end ConvolutionAndProd

section FiniteFieldPlancherel

variable {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]

/-- **Multiplicative Mellin transform of `AddChar.hyperKloostermanSum`**: over a finite field $F$,
for any commutative ring $S$, additive character $\psi : F \to S$, multiplicative character
$\chi : F \to S$, and $k \in \mathbb{N}$,
$\sum_{x \in F^\times} \chi(x)\,\mathrm{Kl}_k(\psi; x) = g(\chi, \psi)^k$. -/
theorem sum_mulChar_mul_hyperKloostermanSum_eq_gaussSum_pow {S : Type*} [CommRing S]
    (ψ : AddChar F S) (χ : MulChar F S) (k : ℕ) :
    ∑ x : Fˣ, χ (x : F) * hyperKloostermanSum ψ k x = gaussSum χ ψ ^ k := by
  classical
  induction k with
  | zero =>
    simp only [hyperKloostermanSum_zero, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
      ↓reduceIte, Units.val_one, map_one, pow_zero]
  | succ m ih =>
    simp_rw [hyperKloostermanSum_succ, mul_sum]
    rw [sum_comm, pow_succ', ← ih, gaussSum_eq_sum_units χ ψ, sum_mul_sum]
    refine sum_congr rfl fun u _ ↦ ?_
    refine (Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun y ↦ ?_).symm
    change (χ (u : F) * ψ (u : F)) * (χ (y : F) * hyperKloostermanSum ψ m y) =
      χ ((u * y : Fˣ) : F) * (hyperKloostermanSum ψ m ((u * y) * u⁻¹) * ψ (u : F))
    rw [mul_comm u y, mul_inv_cancel_right, Units.val_mul, map_mul]
    ring

/-- **Fourier inversion for `AddChar.hyperKloostermanSum`**: over a finite field $F$, for any
complex additive character $\psi$, $k \in \mathbb{N}$, and $c \in F^\times$,
$(|F| - 1)\,\mathrm{Kl}_k(\psi; c) = \sum_{\chi} \chi^{-1}(c)\,g(\chi, \psi)^k$. -/
theorem card_sub_one_mul_hyperKloostermanSum_eq_sum_gaussSum_pow
    (ψ : AddChar F ℂ) (k : ℕ) (c : Fˣ) :
    ((Fintype.card F : ℂ) - 1) * hyperKloostermanSum ψ k c =
      ∑ χ : MulChar F ℂ, χ⁻¹ (c : F) * gaussSum χ ψ ^ k := by
  classical
  have hexp : NeZero (Monoid.exponent Fˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have hexpC : NeZero ((Monoid.exponent Fˣ : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne _)⟩
  simp_rw [← sum_mulChar_mul_hyperKloostermanSum_eq_gaussSum_pow ψ _ k, mul_sum]
  rw [sum_comm]
  have horth (x : Fˣ) :
      ∑ χ : MulChar F ℂ, χ⁻¹ (c : F) * (χ (x : F) * hyperKloostermanSum ψ k x) =
        if x = c then ((Fintype.card F : ℂ) - 1) * hyperKloostermanSum ψ k x else 0 := by
    have hterm (χ : MulChar F ℂ) :
        χ⁻¹ (c : F) * (χ (x : F) * hyperKloostermanSum ψ k x) =
          ((((MulChar.mulEquivToUnitHom χ c)⁻¹ : ℂˣ) : ℂ) *
            (((MulChar.mulEquivToUnitHom χ x : ℂˣ) : ℂ))) * hyperKloostermanSum ψ k x := by
      rw [MulChar.inv_apply_eq_inv']
      simp [MulChar.mulEquivToUnitHom_apply, MulChar.coe_equivToUnitHom, mul_assoc]
    simp_rw [hterm, ← sum_mul]
    have hsum_char :
        (∑ χ : MulChar F ℂ, ((((MulChar.mulEquivToUnitHom χ c)⁻¹ : ℂˣ) : ℂ) *
            (((MulChar.mulEquivToUnitHom χ x : ℂˣ) : ℂ)))) =
          ∑ φ : Fˣ →* ℂˣ, (((φ c)⁻¹ : ℂˣ) : ℂ) * ((φ x : ℂˣ) : ℂ) :=
      Fintype.sum_equiv MulChar.mulEquivToUnitHom.toEquiv _ _ fun _ ↦ rfl
    rw [hsum_char, CommGroup.sum_inv_mul_monoidHom_apply_eq_ite]
    split_ifs with hxc
    · rw [Nat.card_units, Nat.card_eq_fintype_card]
      have hge : 1 ≤ Fintype.card F := Fintype.card_pos; push_cast [hge]; rfl
    · exact zero_mul _
  simp_rw [horth]; simp only [sum_ite_eq', mem_univ, ↓reduceIte]

/-- Trivial-character decomposition of hyper-Kloosterman Fourier inversion for nontrivial
$\psi \ne 1$:
$(|F| - 1)\,\mathrm{Kl}_k(\psi; c) = (-1)^k + \sum_{\chi \ne 1} \chi^{-1}(c)\,g(\chi, \psi)^k$. -/
theorem card_sub_one_mul_hyperKloostermanSum_eq_neg_one_pow_add
    [DecidableEq (MulChar F ℂ)] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (k : ℕ) (c : Fˣ) :
    ((Fintype.card F : ℂ) - 1) * hyperKloostermanSum ψ k c =
      (-1 : ℂ) ^ k +
        ∑ χ ∈ univ.filter (· ≠ (1 : MulChar F ℂ)), χ⁻¹ (c : F) * gaussSum χ ψ ^ k := by
  rw [card_sub_one_mul_hyperKloostermanSum_eq_sum_gaussSum_pow]
  have hsplit := add_sum_erase univ
    (fun χ : MulChar F ℂ ↦ χ⁻¹ (c : F) * gaussSum χ ψ ^ k) (mem_univ 1)
  rw [← hsplit, inv_one, MulChar.one_apply_coe, one_mul, gaussSum_one_left hψ]
  have heq : univ.erase (1 : MulChar F ℂ) = univ.filter (· ≠ (1 : MulChar F ℂ)) := by
    ext χ; simp only [mem_erase, mem_univ, and_true, mem_filter, true_and]
  rw [heq]

/-- **Exact Plancherel / Parseval formula for `AddChar.hyperKloostermanSum`**: over a finite field
$F$ with nontrivial $\psi : F \to \mathbb{C}$, for every $k \in \mathbb{N}$,
$(|F| - 1) \sum_{c \in F^\times} \|\mathrm{Kl}_k(\psi; c)\|^2 = (|F| - 2)\,|F|^k + 1$. -/
theorem card_sub_one_mul_sum_norm_hyperKloostermanSum_sq
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (k : ℕ) :
    ((Fintype.card F : ℝ) - 1) * ∑ c : Fˣ, ‖hyperKloostermanSum ψ k c‖ ^ 2 =
      ((Fintype.card F : ℝ) - 2) * (Fintype.card F : ℝ) ^ k + 1 := by
  classical
  have hprim : ψ.IsPrimitive := IsPrimitive.of_ne_one hψ
  have hexp : NeZero (Monoid.exponent Fˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have hexpC : NeZero ((Monoid.exponent Fˣ : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne _)⟩
  have hplanch :
      ((Fintype.card F : ℝ) - 1) * ∑ c : Fˣ, ‖hyperKloostermanSum ψ k c‖ ^ 2 =
        ∑ χ : MulChar F ℂ, ‖gaussSum χ ψ ^ k‖ ^ 2 := by
    suffices hC :
        (((Fintype.card F : ℂ) - 1) * ∑ c : Fˣ, (‖hyperKloostermanSum ψ k c‖ ^ 2 : ℂ)) =
          ∑ χ : MulChar F ℂ, (‖gaussSum χ ψ ^ k‖ ^ 2 : ℂ) by exact_mod_cast hC
    have hnorm (z : ℂ) : (‖z‖ ^ 2 : ℂ) = z * star z := by
      rw [RCLike.star_def, Complex.mul_conj']
    simp_rw [← sum_mulChar_mul_hyperKloostermanSum_eq_gaussSum_pow ψ _ k, hnorm,
      star_sum, star_mul, MulChar.star_apply', sum_mul_sum]
    conv_rhs => rw [sum_comm]
    conv_rhs => arg 2; ext x; rw [sum_comm]
    have horth (x y : Fˣ) :
        ∑ χ : MulChar F ℂ,
          (χ (x : F) * hyperKloostermanSum ψ k x) *
            (star (hyperKloostermanSum ψ k y) * χ⁻¹ (y : F)) =
          if x = y then
            ((Fintype.card F : ℂ) - 1) *
              (hyperKloostermanSum ψ k x * star (hyperKloostermanSum ψ k x))
          else 0 := by
      have hterm (χ : MulChar F ℂ) :
          (χ (x : F) * hyperKloostermanSum ψ k x) *
              (star (hyperKloostermanSum ψ k y) * χ⁻¹ (y : F)) =
            ((((MulChar.mulEquivToUnitHom χ y)⁻¹ : ℂˣ) : ℂ) *
              (((MulChar.mulEquivToUnitHom χ x : ℂˣ) : ℂ))) *
              (hyperKloostermanSum ψ k x * star (hyperKloostermanSum ψ k y)) := by
        rw [MulChar.inv_apply_eq_inv']
        simp only [MulChar.mulEquivToUnitHom_apply, MulChar.coe_equivToUnitHom,
          Units.val_inv_eq_inv_val]
        ring
      simp_rw [hterm, ← sum_mul]
      have hsum_char :
          (∑ χ : MulChar F ℂ, ((((MulChar.mulEquivToUnitHom χ y)⁻¹ : ℂˣ) : ℂ) *
              (((MulChar.mulEquivToUnitHom χ x : ℂˣ) : ℂ)))) =
            ∑ φ : Fˣ →* ℂˣ, (((φ y)⁻¹ : ℂˣ) : ℂ) * ((φ x : ℂˣ) : ℂ) :=
        Fintype.sum_equiv MulChar.mulEquivToUnitHom.toEquiv _ _ fun _ ↦ rfl
      rw [hsum_char, CommGroup.sum_inv_mul_monoidHom_apply_eq_ite]
      by_cases hxy : x = y
      · subst hxy
        rw [ite_eq_left rfl, ite_eq_left rfl, Nat.card_units, Nat.card_eq_fintype_card]
        have hge : 1 ≤ Fintype.card F := Fintype.card_pos; push_cast [hge]; rfl
      · rw [ite_eq_right hxy, ite_eq_right hxy, zero_mul]
    have hdiag (x : Fˣ) :
        (∑ y : Fˣ, if x = y then
          ((Fintype.card F : ℂ) - 1) *
            (hyperKloostermanSum ψ k x * star (hyperKloostermanSum ψ k x))
          else 0) =
        ((Fintype.card F : ℂ) - 1) *
          (hyperKloostermanSum ψ k x * star (hyperKloostermanSum ψ k x)) := by
      simpa only [mem_univ, ↓reduceIte] using
        (sum_ite_eq univ x fun _ ↦
          ((Fintype.card F : ℂ) - 1) *
            (hyperKloostermanSum ψ k x * star (hyperKloostermanSum ψ k x)))
    simp_rw [horth, hdiag]
    rw [← mul_sum]
  rw [hplanch]
  have hsplit := add_sum_erase univ (fun χ : MulChar F ℂ ↦ ‖gaussSum χ ψ ^ k‖ ^ 2) (mem_univ 1)
  rw [← hsplit, gaussSum_one_left hψ, norm_pow, norm_neg, norm_one, one_pow, one_pow]
  have hrest : ∀ χ ∈ univ.erase (1 : MulChar F ℂ),
      ‖gaussSum χ ψ ^ k‖ ^ 2 = (Fintype.card F : ℝ) ^ k := by
    intro χ hχ; rw [mem_erase] at hχ
    rw [norm_pow, TauCeti.norm_gaussSum hχ.1 hprim, ← pow_mul, mul_comm k 2, pow_mul,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  have hcard_mulChar : Fintype.card (MulChar F ℂ) = Fintype.card F - 1 := by
    have hc := MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity F ℂ
    rwa [Nat.card_units, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
  rw [sum_congr rfl hrest, sum_const, card_erase_of_mem (mem_univ _), card_univ, hcard_mulChar,
    nsmul_eq_mul]
  have hcard2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hsub : ((Fintype.card F - 1 - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 2 := by
    have h : Fintype.card F - 1 - 1 = Fintype.card F - 2 := by omega
    rw [h, Nat.cast_sub hcard2, Nat.cast_ofNat]
  rw [hsub]; ring

private lemma rpow_div_two_eq_sqrt_pow {Q : ℝ} (hQ : 0 ≤ Q) (m : ℕ) :
    Q ^ ((m : ℝ) / 2) = Real.sqrt (Q ^ m) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hQ]
  congr 1; ring

/-- Exact closed form of the root-mean-square average of `AddChar.hyperKloostermanSum` over
$F^\times$ for nontrivial $\psi \ne 1$. -/
theorem sqrt_avg_norm_hyperKloostermanSum_sq_eq {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (k : ℕ) :
    Real.sqrt ((∑ c : Fˣ, ‖hyperKloostermanSum ψ k c‖ ^ 2) / ((Fintype.card F : ℝ) - 1)) =
      Real.sqrt (((Fintype.card F : ℝ) - 2) * (Fintype.card F : ℝ) ^ k + 1) /
        ((Fintype.card F : ℝ) - 1) := by
  have hQ2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hQm1 : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by linarith
  have hdiv :
      (∑ c : Fˣ, ‖hyperKloostermanSum ψ k c‖ ^ 2) / ((Fintype.card F : ℝ) - 1) =
        (((Fintype.card F : ℝ) - 2) * (Fintype.card F : ℝ) ^ k + 1) /
          ((Fintype.card F : ℝ) - 1) ^ 2 := by
    rw [div_eq_div_iff hQm1.ne' (pow_ne_zero 2 hQm1.ne')]
    have hparseval := card_sub_one_mul_sum_norm_hyperKloostermanSum_sq hψ k
    linear_combination ((Fintype.card F : ℝ) - 1) * hparseval
  rw [hdiv, Real.sqrt_div (by positivity), Real.sqrt_sq hQm1.le]

/-- **Root-mean-square hyper-Kloosterman bound**: for $\psi \ne 1$ over a finite field $F$,
$(\frac{1}{|F| - 1} \sum_{c \in F^\times} \|\mathrm{Kl}_k(\psi; c)\|^2)^{1/2} \le |F|^{k/2}$. -/
theorem sqrt_avg_norm_hyperKloostermanSum_sq_le {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (k : ℕ) :
    Real.sqrt ((∑ c : Fˣ, ‖hyperKloostermanSum ψ k c‖ ^ 2) / ((Fintype.card F : ℝ) - 1)) ≤
      (Fintype.card F : ℝ) ^ ((k : ℝ) / 2) := by
  have hQ2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hQ0 : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hQm1 : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by linarith
  have hQpow1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ k := one_le_pow₀ (by linarith)
  rw [sqrt_avg_norm_hyperKloostermanSum_sq_eq hψ k, div_le_iff₀ hQm1,
    rpow_div_two_eq_sqrt_pow hQ0.le k]
  have hmul : Real.sqrt ((Fintype.card F : ℝ) ^ k) * ((Fintype.card F : ℝ) - 1) =
      Real.sqrt ((Fintype.card F : ℝ) ^ k * ((Fintype.card F : ℝ) - 1) ^ 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hQm1.le]
  rw [hmul]
  refine Real.sqrt_le_sqrt ?_
  have : 0 ≤ ((Fintype.card F : ℝ) - 2) * ((Fintype.card F : ℝ) - 1) :=
    mul_nonneg (by linarith) hQm1.le
  nlinarith

/-- Strict root-mean-square hyper-Kloosterman bound when $|F| \ge 3$:
$(\frac{1}{|F| - 1} \sum_{c \in F^\times} \|\mathrm{Kl}_k(\psi; c)\|^2)^{1/2} < |F|^{k/2}$. -/
theorem sqrt_avg_norm_hyperKloostermanSum_sq_lt {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (hcard : 3 ≤ Fintype.card F) (k : ℕ) :
    Real.sqrt ((∑ c : Fˣ, ‖hyperKloostermanSum ψ k c‖ ^ 2) / ((Fintype.card F : ℝ) - 1)) <
      (Fintype.card F : ℝ) ^ ((k : ℝ) / 2) := by
  have hQ3 : (3 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hcard
  have hQ0 : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hQm1 : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by linarith
  have hQpow1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ k := one_le_pow₀ (by linarith)
  have hnum_pos : (0 : ℝ) ≤ ((Fintype.card F : ℝ) - 2) * (Fintype.card F : ℝ) ^ k + 1 :=
    add_nonneg (mul_nonneg (by linarith) (by positivity)) zero_le_one
  rw [sqrt_avg_norm_hyperKloostermanSum_sq_eq hψ k, div_lt_iff₀ hQm1,
    rpow_div_two_eq_sqrt_pow hQ0.le k]
  have hmul : Real.sqrt ((Fintype.card F : ℝ) ^ k) * ((Fintype.card F : ℝ) - 1) =
      Real.sqrt ((Fintype.card F : ℝ) ^ k * ((Fintype.card F : ℝ) - 1) ^ 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hQm1.le]
  rw [hmul]
  refine Real.sqrt_lt_sqrt hnum_pos ?_
  have hpos : 0 < (((Fintype.card F : ℝ) - 2) * ((Fintype.card F : ℝ) - 1)) *
      (Fintype.card F : ℝ) ^ k :=
    mul_pos (mul_pos (by linarith) hQm1) (by positivity)
  nlinarith

/-- **Mordell's individual hyper-Kloosterman bound** (square-root form): for $\psi \ne 1$ over a
finite field $F$, $k \in \mathbb{N}$, and $c \in F^\times$,
$\|\mathrm{Kl}_k(\psi; c)\| \le \sqrt{|F|^{k+1}} / \sqrt{|F| - 1}$. -/
theorem norm_hyperKloostermanSum_le_sqrt_div {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (k : ℕ) (c : Fˣ) :
    ‖hyperKloostermanSum ψ k c‖ ≤
      Real.sqrt ((Fintype.card F : ℝ) ^ (k + 1)) / Real.sqrt ((Fintype.card F : ℝ) - 1) := by
  have hQ2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hQm1 : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by linarith
  have hQpow1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ k := one_le_pow₀ (by linarith)
  have hsingle : ‖hyperKloostermanSum ψ k c‖ ^ 2 ≤ ∑ x : Fˣ, ‖hyperKloostermanSum ψ k x‖ ^ 2 :=
    single_le_sum (f := fun x : Fˣ ↦ ‖hyperKloostermanSum ψ k x‖ ^ 2)
      (fun x _ ↦ sq_nonneg _) (mem_univ c)
  have hprod : ((Fintype.card F : ℝ) - 1) * ‖hyperKloostermanSum ψ k c‖ ^ 2 ≤
      (Fintype.card F : ℝ) ^ (k + 1) := by
    calc ((Fintype.card F : ℝ) - 1) * ‖hyperKloostermanSum ψ k c‖ ^ 2
        ≤ ((Fintype.card F : ℝ) - 1) * ∑ x : Fˣ, ‖hyperKloostermanSum ψ k x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsingle hQm1.le
      _ = ((Fintype.card F : ℝ) - 2) * (Fintype.card F : ℝ) ^ k + 1 :=
          card_sub_one_mul_sum_norm_hyperKloostermanSum_sq hψ k
      _ ≤ (Fintype.card F : ℝ) ^ (k + 1) := by rw [pow_succ']; nlinarith
  have hdiv : ‖hyperKloostermanSum ψ k c‖ ^ 2 ≤
      (Fintype.card F : ℝ) ^ (k + 1) / ((Fintype.card F : ℝ) - 1) :=
    (le_div_iff₀ hQm1).mpr (mul_comm _ ((Fintype.card F : ℝ) - 1) ▸ hprod)
  rw [← Real.sqrt_div (by positivity), ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hdiv

/-- **Mordell's individual hyper-Kloosterman bound** (real-power form): for $\psi \ne 1$ over a
finite field $F$, $k \in \mathbb{N}$, and $c \in F^\times$,
$\|\mathrm{Kl}_k(\psi; c)\| \le |F|^{(k+1)/2} / \sqrt{|F| - 1}$. -/
theorem norm_hyperKloostermanSum_le_rpow {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (k : ℕ) (c : Fˣ) :
    ‖hyperKloostermanSum ψ k c‖ ≤
      (Fintype.card F : ℝ) ^ (((k : ℝ) + 1) / 2) / Real.sqrt ((Fintype.card F : ℝ) - 1) := by
  have hQ0 : (0 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.cast_nonneg _
  have hrpow : (Fintype.card F : ℝ) ^ (((k : ℝ) + 1) / 2) =
      Real.sqrt ((Fintype.card F : ℝ) ^ (k + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using rpow_div_two_eq_sqrt_pow hQ0 (k + 1)
  rw [hrpow]
  exact norm_hyperKloostermanSum_le_sqrt_div hψ k c

end FiniteFieldPlancherel

end AddChar

/-! ### 4. Concrete `[Nontrivial]` witnesses on `ZMod 3` and `ZMod 5` -/

section Witnesses

/-- Active positive and negative membership witnesses for `Units.hyperbolaFinset` in dimension
$k = 3$ over the nontrivial finite field `ZMod 5`, together with its exact cardinality
$4^{3 - 1} = 16$. -/
theorem Units.exists_hyperbolaFinset_mem_and_not_mem_zmod_five :
    ∃ _ : Fact (Nat.Prime 5),
      Nontrivial (ZMod 5) ∧
        #(Units.hyperbolaFinset 3 (1 : (ZMod 5)ˣ)) = 16 ∧
        (∃ u : Fin 3 → (ZMod 5)ˣ, u ∈ Units.hyperbolaFinset 3 (1 : (ZMod 5)ˣ)) ∧
        (∃ u : Fin 3 → (ZMod 5)ˣ, u ∉ Units.hyperbolaFinset 3 (1 : (ZMod 5)ˣ)) := by
  let hp : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcard : #(Units.hyperbolaFinset 3 (1 : (ZMod 5)ˣ)) = 16 := by
    rw [Units.card_hyperbolaFinset (by decide : 1 ≤ 3), Fintype.card_units, ZMod.card]
    norm_num
  let u2 : (ZMod 5)ˣ := Units.mk0 2 (by decide)
  refine ⟨hp, inferInstance, hcard, ⟨fun _ ↦ 1, by simp⟩, ⟨fun _ ↦ u2, ?_⟩⟩
  rw [Units.mem_hyperbolaFinset, Fin.prod_univ_three]
  intro h; exact absurd (congrArg Units.val h) (by decide)

/-- Concrete hyper-Kloosterman witness on `ZMod 3`: $\sum_{c \in (\mathrm{ZMod}\,3)^\times}
\|\mathrm{Kl}_3(\psi_3; c)\|^2 = 14$ (matching $((3 - 2) \cdot 3^3 + 1) / (3 - 1) = 14$) and
Mordell's bound $\|\mathrm{Kl}_3(\psi_3; c)\| \le 9 / \sqrt{2}$ for every
$c \in (\mathrm{ZMod}\,3)^\times$. -/
theorem AddChar.hyperKloostermanSum_zmod_three_witness :
    ∃ _ : Fact (Nat.Prime 3),
      Nontrivial (ZMod 3) ∧
        ∑ c : (ZMod 3)ˣ, ‖AddChar.hyperKloostermanSum (ZMod.stdAddChar (N := 3)) 3 c‖ ^ 2 = 14 ∧
        ∀ c : (ZMod 3)ˣ,
          ‖AddChar.hyperKloostermanSum (ZMod.stdAddChar (N := 3)) 3 c‖ ≤ 9 / Real.sqrt 2 := by
  let hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hψ : (ZMod.stdAddChar (N := 3)) ≠ 1 :=
    AddChar.IsPrimitive.ne_one (ZMod.isPrimitive_stdAddChar 3)
  refine ⟨hp, inferInstance, ?_, fun c ↦ ?_⟩
  · have h := AddChar.card_sub_one_mul_sum_norm_hyperKloostermanSum_sq hψ 3
    rw [ZMod.card] at h; norm_num at h; linarith
  · have hm := AddChar.norm_hyperKloostermanSum_le_sqrt_div hψ 3 c
    rw [ZMod.card] at hm
    have hnum : Real.sqrt (((3 : ℕ) : ℝ) ^ (3 + 1)) = 9 := by
      rw [show ((3 : ℕ) : ℝ) ^ (3 + 1) = 9 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    have hden : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
    rwa [hnum, hden] at hm

end Witnesses
