/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.InverseExtension
public import Mathlib.Algebra.Star.Pi

/-!
# Billhardt Congruences, $\lambda$-Wreath Products, and Houghton's Wreath Product

This module develops Billhardt and split Billhardt congruences on inverse semigroups, the
$\lambda$-wreath product $K \mathrm{Wr}^\lambda T$, Billhardt's Kaloužnin–Krasner embedding
theorem (Lawson Theorem 5.3.5), the split Billhardt structure theorem (Lawson Theorem 5.3.12),
and Houghton's wreath product $K \mathrm{Wr}^H T = P_{K, T} \bowtie T$, all proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Billhardt and split Billhardt congruences**
   (`PaperLib.InverseSemigroup.IsBillhardtTransversal`,
   `PaperLib.InverseSemigroup.IsBillhardtCon`,
   `PaperLib.InverseSemigroup.IsSplitBillhardtTransversal`,
   `PaperLib.InverseSemigroup.IsSplitBillhardtCon`): transversals $\xi : S/\theta \to S$
   satisfying $\mathbf{d}(s) \le \mathbf{d}(\xi([s]_\theta))$ for all $s \in S$, and homomorphic
   (split) Billhardt transversals.
2. **$\lambda$-wreath product** (`PaperLib.InverseSemigroup.lambdaWreathAction`,
   `PaperLib.InverseSemigroup.LambdaWreath`): the action of $T$ on $K^T$ by
   $(t \cdot f)(x) = f(x t)$ and the $\lambda$-semidirect product $K \mathrm{Wr}^\lambda T =
   K^T *^\lambda T$.
3. **Billhardt's embedding theorem (Lawson Theorem 5.3.5)**
   (`PaperLib.InverseSemigroup.billhardtEmbedding`,
   `PaperLib.InverseSemigroup.billhardtEmbedding_injective`,
   `PaperLib.InverseSemigroup.billhardtEmbedding_recovery`): for any Billhardt transversal $\xi$ to
   $\theta$, the map $\phi(s) = (f_s, [s]_\theta)$ with
   $f_s(t) = \xi(t \mathbf{r}([s]_\theta)) s \xi(t [s]_\theta)^*$ is an injective homomorphism
   $S \hookrightarrow \mathrm{Ker}\,\theta \mathrm{Wr}^\lambda (S/\theta)$ satisfying the
   recovery formula $s = \xi(\mathbf{r}([s]_\theta))^* f_s(\mathbf{r}([s]_\theta)) \xi([s]_\theta)$.
4. **Split Billhardt structure theorem (Lawson Theorem 5.3.12)**
   (`PaperLib.InverseSemigroup.splitBillhardtAction`,
   `PaperLib.InverseSemigroup.splitBillhardtAction_isAFRAction`,
   `PaperLib.InverseSemigroup.splitBillhardtEquiv`): for a split Billhardt transversal $\xi$,
   conjugation $t \cdot a = \xi(t) a \xi(t)^*$ gives an (AFR) action of $S/\theta$ on
   $\mathrm{Ker}\,\theta$ along $\theta^\natural|_{\mathrm{Ker}\,\theta}$ and an isomorphism
   $S \simeq^* \mathrm{Ker}\,\theta \bowtie (S/\theta)$ sending
   $s \mapsto (s \xi([s]_\theta)^*, [s]_\theta)$.
5. **Houghton's wreath product** (`PaperLib.InverseSemigroup.HoughtonBase`,
   `PaperLib.InverseSemigroup.HoughtonBase.instInverseSemigroup`,
   `PaperLib.InverseSemigroup.houghtonAction`,
   `PaperLib.InverseSemigroup.houghtonAction_isAFRAction`,
   `PaperLib.InverseSemigroup.HoughtonWreath`): the inverse semigroup
   $P_{K, T} = \bigcup_{e \in E(T)} K^{T e}$ of functions from principal left ideals of $T$ into
   $K$ under pointwise multiplication on the intersection, the $T$-action
   $(t \cdot \alpha)(x) = \alpha(x t)$ on $(\mathrm{dom}\,\alpha) t^*$, its (AFR) property, and
   Houghton's wreath product $K \mathrm{Wr}^H T = P_{K, T} \bowtie T$.

## Main definitions

- `PaperLib.InverseSemigroup.IsBillhardtTransversal`, `PaperLib.InverseSemigroup.IsBillhardtCon`,
  `PaperLib.InverseSemigroup.IsSplitBillhardtTransversal`,
  `PaperLib.InverseSemigroup.IsSplitBillhardtCon`.
- `PaperLib.InverseSemigroup.lambdaWreathAction`, `PaperLib.InverseSemigroup.LambdaWreath`,
  `PaperLib.InverseSemigroup.billhardtFunc`, `PaperLib.InverseSemigroup.billhardtEmbedding`.
- `PaperLib.InverseSemigroup.splitBillhardtAction`,
  `PaperLib.InverseSemigroup.splitBillhardtEquiv`.
- `PaperLib.InverseSemigroup.principalLeftIdeal`, `PaperLib.InverseSemigroup.HoughtonBase`,
  `PaperLib.InverseSemigroup.HoughtonBase.epsHom`, `PaperLib.InverseSemigroup.houghtonAction`,
  `PaperLib.InverseSemigroup.HoughtonWreath`.

## Main results

- `PaperLib.InverseSemigroup.IsBillhardtTransversal.mul_domIdem_transversal`,
  `PaperLib.InverseSemigroup.IsBillhardtTransversal.ranIdem_naturalLE_domIdem_star`,
  `PaperLib.InverseSemigroup.IsBillhardtTransversal.domIdem_transversal_mul_star`,
  `PaperLib.InverseSemigroup.IsBillhardtTransversal.prod_mem_conKernel`,
  `PaperLib.InverseSemigroup.IsSplitBillhardtCon.isBillhardtCon`,
  `PaperLib.InverseSemigroup.isSplitBillhardtCon_bot`,
  `PaperLib.InverseSemigroup.isBillhardtCon_bot`: fundamental properties and canonical examples
  of Billhardt and split Billhardt transversals and congruences.
- `PaperLib.InverseSemigroup.billhardtFunc_ran_act`,
  `PaperLib.InverseSemigroup.billhardtEmbedding_recovery`,
  `PaperLib.InverseSemigroup.billhardtEmbedding_injective`,
  `PaperLib.InverseSemigroup.billhardtEmbedding_isConNormalExtensionEmbedding`: Billhardt's
  Kaloužnin–Krasner embedding theorem (Lawson Theorem 5.3.5).
- `PaperLib.InverseSemigroup.splitBillhardtAction_isAFRAction`,
  `PaperLib.InverseSemigroup.splitBillhardtEquiv_isConNormalExtensionIso`: the split Billhardt
  structure theorem (Lawson Theorem 5.3.12).
- `PaperLib.InverseSemigroup.principalLeftIdeal_injective`,
  `PaperLib.InverseSemigroup.principalLeftIdeal_inter`,
  `PaperLib.InverseSemigroup.mul_mem_principalLeftIdeal_of_mem_ranIdem_mul`,
  `PaperLib.InverseSemigroup.HoughtonBase.instInverseSemigroup`,
  `PaperLib.InverseSemigroup.HoughtonBase.epsHom_surjective`,
  `PaperLib.InverseSemigroup.houghtonAction_isAFRAction`: inverse semigroup structure of
  $P_{K, T}$ and the (AFR) property of Houghton's wreath product $K \mathrm{Wr}^H T$.

## References

- B. Billhardt, *On a wreath product embedding and idempotent pure congruences on inverse
  semigroups*, Semigroup Forum 45 (1992), 45–54, `doi:10.1007/bf03025748`.
- C. H. Houghton, *Wreath Products of Groupoids*, J. London Math. Soc. (2) 10 (1975), 179–188,
  `doi:10.1112/jlms/s2-10.2.179`.
- M. V. Lawson, *Inverse Semigroups: The Theory of Partial Symmetries*, World Scientific,
  Singapore, 1998, `doi:10.1142/3645`, ISBN 981-02-3316-7.
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press, 1995,
  `doi:10.1093/oso/9780198511946.001.0001`, ISBN 0-19-851194-9.
- A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups, Volume II*,
  American Mathematical Society, Providence, RI, 1967, `doi:10.1090/surv/007.2`,
  ISBN 978-0-8218-0272-4.

## Tags

inverse semigroup, Billhardt congruence, wreath product, Houghton wreath product, AFR action
-/

public section

open InverseSemigroup

namespace PaperLib.InverseSemigroup

section Helpers

private lemma mul_idem_of_domIdem_naturalLE {S : Type*} [InverseSemigroup S] {s e : S}
    (he : e ∈ idempotents S) (hle : NaturalLE (domIdem s) e) : s * e = s := by
  have hd := (naturalLE_iff_mul_eq_left_of_mem_idempotents
    (domIdem_mem_idempotents s) he).mp hle
  calc s * e = (s * domIdem s) * e := by rw [mul_domIdem]
    _ = s * (domIdem s * e) := mul_assoc _ _ _
    _ = s * domIdem s := by rw [hd]
    _ = s := mul_domIdem s

private lemma idem_mul_of_ranIdem_naturalLE {S : Type*} [InverseSemigroup S] {s e : S}
    (he : e ∈ idempotents S) (hle : NaturalLE (ranIdem s) e) : e * s = s := by
  have hr := (naturalLE_iff_mul_eq_right_of_mem_idempotents
    (ranIdem_mem_idempotents s) he).mp hle
  calc e * s = e * (ranIdem s * s) := by rw [ranIdem_mul]
    _ = (e * ranIdem s) * s := (mul_assoc _ _ _).symm
    _ = ranIdem s * s := by rw [hr]
    _ = s := ranIdem_mul s

private lemma mulHom_naturalLE {A B : Type*} [InverseSemigroup A] [InverseSemigroup B]
    (f : A →ₙ* B) {u v : A} (huv : NaturalLE u v) : NaturalLE (f u) (f v) := by
  rw [naturalLE_iff] at huv ⊢
  rw [← map_star f, ← map_mul f, ← map_mul f, ← huv]

private lemma mulHom_mem_idempotents {A B : Type*} [InverseSemigroup A] [InverseSemigroup B]
    (f : A →ₙ* B) {e : A} (he : e ∈ idempotents A) : f e ∈ idempotents B := by
  rw [mem_idempotents_iff, ← map_mul, mem_idempotents_iff.mp he]

end Helpers

/-! ### 1. Billhardt and Split Billhardt Congruences -/

section BillhardtCongruences

variable {S : Type*} [InverseSemigroup S]

/-- A map $\xi : S/\theta \to S$ is a *Billhardt transversal* to a congruence $\theta$ on an
inverse semigroup $S$ if:
1. $[\xi(t)]_\theta = t$ for all $t \in S/\theta$ ($\xi$ is a transversal of $\theta$-classes);
2. $\mathbf{d}(s) \le \mathbf{d}(\xi([s]_\theta))$ in the natural partial order for all $s \in S$.
-/
@[expose] def IsBillhardtTransversal (θ : Con S) (ξ : θ.Quotient → S) : Prop :=
  (∀ t : θ.Quotient, (ξ t : θ.Quotient) = t) ∧
    ∀ s : S, NaturalLE (domIdem s) (domIdem (ξ s))

/-- Definitional unfolding of `PaperLib.InverseSemigroup.IsBillhardtTransversal`. -/
lemma isBillhardtTransversal_def (θ : Con S) (ξ : θ.Quotient → S) :
    IsBillhardtTransversal θ ξ =
      ((∀ t : θ.Quotient, (ξ t : θ.Quotient) = t) ∧
        ∀ s : S, NaturalLE (domIdem s) (domIdem (ξ s))) := rfl

/-- A congruence $\theta$ on an inverse semigroup $S$ is a *Billhardt congruence* if it admits
a Billhardt transversal. -/
@[expose] def IsBillhardtCon (θ : Con S) : Prop :=
  ∃ ξ : θ.Quotient → S, IsBillhardtTransversal θ ξ

/-- A homomorphism $\xi : S/\theta \to_{\mathrm{n}*} S$ is a *split Billhardt transversal* to
$\theta$ if its underlying function is a Billhardt transversal. -/
@[expose] def IsSplitBillhardtTransversal (θ : Con S) (ξ : θ.Quotient →ₙ* S) : Prop :=
  IsBillhardtTransversal θ ξ

/-- A congruence $\theta$ on an inverse semigroup $S$ is a *split Billhardt congruence* if it
admits a split Billhardt transversal. -/
@[expose] def IsSplitBillhardtCon (θ : Con S) : Prop :=
  ∃ ξ : θ.Quotient →ₙ* S, IsSplitBillhardtTransversal θ ξ

/-- Every split Billhardt congruence is a Billhardt congruence. -/
theorem IsSplitBillhardtCon.isBillhardtCon {θ : Con S} (hθ : IsSplitBillhardtCon θ) :
    IsBillhardtCon θ :=
  let ⟨ξ, hξ⟩ := hθ
  ⟨ξ, hξ⟩

namespace IsBillhardtTransversal

variable {θ : Con S} {ξ : θ.Quotient → S}

/-- For a Billhardt transversal $\xi$ to $\theta$ and any $s \in S$,
$s = s \mathbf{d}(\xi([s]_\theta))$. -/
theorem mul_domIdem_transversal (hξ : IsBillhardtTransversal θ ξ) (s : S) :
    s * domIdem (ξ s) = s :=
  mul_idem_of_domIdem_naturalLE (domIdem_mem_idempotents _) (hξ.2 s)

/-- For a Billhardt transversal $\xi$ to $\theta$ and any $s \in S$,
$\mathbf{r}(s) \le \mathbf{d}(\xi([s^*]_\theta))$. -/
theorem ranIdem_naturalLE_domIdem_star (hξ : IsBillhardtTransversal θ ξ) (s : S) :
    NaturalLE (ranIdem s) (domIdem (ξ (star (s : θ.Quotient)))) := by
  have h := hξ.2 (star s)
  simpa only [domIdem_star, Con.coe_star] using h

/-- For a Billhardt transversal $\xi$ to $\theta$ and any $s \in S$,
$\mathbf{d}(\xi([s]_\theta)) s^* = s^*$. -/
theorem domIdem_transversal_mul_star (hξ : IsBillhardtTransversal θ ξ) (s : S) :
    domIdem (ξ s) * star s = star s := by
  have h := congrArg star (hξ.mul_domIdem_transversal s)
  simpa only [star_mul, star_domIdem] using h

/-- For any $x, y \in S$, $x y \mathbf{d}(\xi([x]_\theta [y]_\theta)) = x y$. -/
theorem mul_domIdem_transversal_mul (hξ : IsBillhardtTransversal θ ξ) (x y : S) :
    x * y * domIdem (ξ ((x : θ.Quotient) * (y : θ.Quotient))) = x * y := by
  simpa only [← Con.coe_mul] using hξ.mul_domIdem_transversal (x * y)

/-- For any $s \in S$ and $t \in S/\theta$,
$\xi(t \mathbf{r}([s]_\theta)) s \xi(t [s]_\theta)^* \in \mathrm{Ker}\,\theta$. -/
theorem prod_mem_conKernel (hξ : IsBillhardtTransversal θ ξ) (t : θ.Quotient) (s : S) :
    ξ (t * ranIdem (s : θ.Quotient)) * s * star (ξ (t * (s : θ.Quotient))) ∈ conKernel θ := by
  rw [mem_conKernel_iff_coe_mem_idempotents]
  simp only [Con.coe_mul, ← Con.coe_star, hξ.1]
  rw [mul_assoc t (ranIdem (s : θ.Quotient)) (s : θ.Quotient), ranIdem_mul]
  exact mul_star_self_mem_idempotents (t * (s : θ.Quotient))

end IsBillhardtTransversal

end BillhardtCongruences

/-- The equality congruence `⊥` on any inverse semigroup is a split Billhardt congruence. -/
theorem isSplitBillhardtCon_bot (S : Type*) [InverseSemigroup S] :
    IsSplitBillhardtCon (⊥ : Con S) := by
  let ξ : (⊥ : Con S).Quotient →ₙ* S :=
    { toFun := Quotient.lift id fun _ _ h ↦ h
      map_mul' := fun t u ↦ Con.induction_on₂ t u fun _ _ ↦ rfl }
  refine ⟨ξ, fun t ↦ Con.induction_on t fun _ ↦ rfl, fun s ↦ ?_⟩
  change NaturalLE (domIdem s) (domIdem s)
  exact NaturalLE.refl _

/-- The equality congruence `⊥` on any inverse semigroup is a Billhardt congruence. -/
theorem isBillhardtCon_bot (S : Type*) [InverseSemigroup S] :
    IsBillhardtCon (⊥ : Con S) :=
  (isSplitBillhardtCon_bot S).isBillhardtCon

/-! ### 2. $\lambda$-Wreath Product and Billhardt's Embedding Theorem -/

section LambdaWreathAndBillhardt

/-- Inverse semigroup structure on the function power $\prod_i K_i$ with pointwise
multiplication and pointwise `star`. -/
scoped instance instInverseSemigroupPi {ι : Type*} {K : ι → Type*}
    [∀ i, InverseSemigroup (K i)] : InverseSemigroup (∀ i, K i) where
  mul_star_mul_self f := funext fun i ↦ mul_star_mul_self (f i)
  comm_of_idempotent {_ _} he hf := funext fun i ↦
    comm_of_idempotent (congrFun he i) (congrFun hf i)

/-- The canonical left action of $T$ on $K^T = (T \to K)$ by endomorphisms given by
$(t \cdot f)(x) = f(x t)$. -/
@[expose] def lambdaWreathAction (K T : Type*) [InverseSemigroup K] [InverseSemigroup T] :
    EndAction T (T → K) where
  act t f x := f (x * t)
  act_mul _ _ _ := rfl
  mul_act t u f := funext fun x ↦ congrArg f (mul_assoc x t u).symm

/-- Pointwise evaluation of `PaperLib.InverseSemigroup.lambdaWreathAction`. -/
@[simp, grind =] lemma lambdaWreathAction_apply {K T : Type*}
    [InverseSemigroup K] [InverseSemigroup T] (t : T) (f : T → K) (x : T) :
    (lambdaWreathAction K T).act t f x = f (x * t) := rfl

/-- The *$\lambda$-wreath product* $K \mathrm{Wr}^\lambda T = K^T *^\lambda T$. -/
abbrev LambdaWreath (K T : Type*) [InverseSemigroup K] [InverseSemigroup T] : Type _ :=
  LambdaSemidirect (lambdaWreathAction K T)

section BillhardtEmbedding

variable {S : Type*} [InverseSemigroup S] {θ : Con S} {ξ : θ.Quotient → S}

/-- The first component $f_s : S/\theta \to \mathrm{Ker}\,\theta$ of Billhardt's embedding,
defined by $f_s(t) = \xi(t \mathbf{r}([s]_\theta)) s \xi(t [s]_\theta)^*$. -/
@[expose] def billhardtFunc (hξ : IsBillhardtTransversal θ ξ) (s : S) (t : θ.Quotient) :
    conKernel θ :=
  ⟨ξ (t * ranIdem (s : θ.Quotient)) * s * star (ξ (t * (s : θ.Quotient))),
   hξ.prod_mem_conKernel t s⟩

/-- Coercion of `billhardtFunc hξ s t` to `S`. -/
@[simp, grind =] lemma billhardtFunc_val (hξ : IsBillhardtTransversal θ ξ) (s : S)
    (t : θ.Quotient) :
    (billhardtFunc hξ s t : S) =
      ξ (t * ranIdem (s : θ.Quotient)) * s * star (ξ (t * (s : θ.Quotient))) := rfl

/-- Range-stabilization of $f_s$: $\mathbf{r}([s]_\theta) \cdot f_s = f_s$. -/
theorem billhardtFunc_ran_act (hξ : IsBillhardtTransversal θ ξ) (s : S) :
    (lambdaWreathAction (conKernel θ) θ.Quotient).act (ranIdem (s : θ.Quotient))
      (billhardtFunc hξ s) = billhardtFunc hξ s := by
  funext t
  apply Subtype.ext
  change ξ (t * ranIdem (s : θ.Quotient) * ranIdem (s : θ.Quotient)) * s *
      star (ξ (t * ranIdem (s : θ.Quotient) * (s : θ.Quotient))) =
    ξ (t * ranIdem (s : θ.Quotient)) * s * star (ξ (t * (s : θ.Quotient)))
  rw [mul_assoc t (ranIdem (s : θ.Quotient)) (ranIdem (s : θ.Quotient)),
    mem_idempotents_iff.mp (ranIdem_mem_idempotents (s : θ.Quotient)),
    mul_assoc t (ranIdem (s : θ.Quotient)) (s : θ.Quotient), ranIdem_mul]

private lemma billhardtFunc_mul (hξ : IsBillhardtTransversal θ ξ) (q s : S) (t : θ.Quotient) :
    (billhardtFunc hξ q (t * ranIdem ((q * s : S) : θ.Quotient)) : S) *
      (billhardtFunc hξ s (t * (q : θ.Quotient)) : S) =
    (billhardtFunc hξ (q * s) t : S) := by
  simp only [billhardtFunc_val]
  have h1 : t * ranIdem ((q * s : S) : θ.Quotient) * ranIdem (q : θ.Quotient) =
      t * ranIdem ((q * s : S) : θ.Quotient) := by
    rw [mul_assoc, Con.coe_mul,
      (naturalLE_iff_mul_eq_left_of_mem_idempotents (ranIdem_mem_idempotents _)
        (ranIdem_mem_idempotents _)).mp
        (ranIdem_mul_naturalLE_left (q : θ.Quotient) (s : θ.Quotient))]
  have h2 : t * ranIdem ((q * s : S) : θ.Quotient) * (q : θ.Quotient) =
      t * (q : θ.Quotient) * ranIdem (s : θ.Quotient) := by
    rw [mul_assoc, Con.coe_mul, ranIdem_mul_left, ← mul_assoc]
  rw [h1, h2]
  let a : S := ξ (t * ranIdem ((q * s : S) : θ.Quotient)) * q
  let b : S := ξ (t * (q : θ.Quotient) * ranIdem (s : θ.Quotient))
  have ha_coe : (a : θ.Quotient) = t * (q : θ.Quotient) * ranIdem (s : θ.Quotient) := by
    change ((ξ (t * ranIdem ((q * s : S) : θ.Quotient)) : S) : θ.Quotient) * (q : θ.Quotient) = _
    rw [hξ.1, h2]
  have hab : a * (star b * b) = a := by
    have h := hξ.mul_domIdem_transversal a
    rw [ha_coe] at h
    exact h
  calc a * star b * (b * s * star (ξ (t * (q : θ.Quotient) * (s : θ.Quotient))))
      = (a * (star b * b)) * s * star (ξ (t * (q : θ.Quotient) * (s : θ.Quotient))) := by
        simp only [mul_assoc]
    _ = a * s * star (ξ (t * (q : θ.Quotient) * (s : θ.Quotient))) := by rw [hab]
    _ = ξ (t * ranIdem ((q * s : S) : θ.Quotient)) * (q * s) *
          star (ξ (t * ((q * s : S) : θ.Quotient))) := by
        simp only [a, Con.coe_mul, mul_assoc]

/-- **Billhardt's embedding** (Lawson Theorem 5.3.5): for any Billhardt transversal $\xi$ to a
congruence $\theta$ on $S$, the map $s \mapsto (f_s, [s]_\theta)$ is a semigroup homomorphism
$S \to_{\mathrm{n}*} \mathrm{Ker}\,\theta \mathrm{Wr}^\lambda (S/\theta)$. -/
@[expose] def billhardtEmbedding (hξ : IsBillhardtTransversal θ ξ) :
    S →ₙ* LambdaWreath (conKernel θ) θ.Quotient where
  toFun s := ⟨billhardtFunc hξ s, (s : θ.Quotient), billhardtFunc_ran_act hξ s⟩
  map_mul' q s := by
    apply LambdaSemidirect.ext _ (Con.coe_mul q s)
    funext t
    apply Subtype.ext
    exact (billhardtFunc_mul hξ q s t).symm

/-- First component of `billhardtEmbedding hξ s`. -/
@[simp, grind =] lemma billhardtEmbedding_fst (hξ : IsBillhardtTransversal θ ξ) (s : S) :
    (billhardtEmbedding hξ s).fst = billhardtFunc hξ s := rfl

/-- Second component of `billhardtEmbedding hξ s`. -/
@[simp, grind =] lemma billhardtEmbedding_snd (hξ : IsBillhardtTransversal θ ξ) (s : S) :
    (billhardtEmbedding hξ s).snd = (s : θ.Quotient) := rfl

/-- Recovery formula (proof of Lawson Theorem 5.3.5):
for every $s \in S$,
$s = \xi(\mathbf{r}([s]_\theta))^* f_s(\mathbf{r}([s]_\theta)) \xi([s]_\theta)$. -/
theorem billhardtEmbedding_recovery (hξ : IsBillhardtTransversal θ ξ) (s : S) :
    s = star (ξ (ranIdem (s : θ.Quotient))) *
      (billhardtFunc hξ s (ranIdem (s : θ.Quotient)) : S) *
      ξ (s : θ.Quotient) := by
  simp only [billhardtFunc_val,
    mem_idempotents_iff.mp (ranIdem_mem_idempotents (s : θ.Quotient)), ranIdem_mul]
  have h1 : domIdem (ξ (ranIdem (s : θ.Quotient))) * s = s := by
    have hr := hξ.2 (ranIdem s)
    have hrcoe : ((ranIdem s : S) : θ.Quotient) = ranIdem (s : θ.Quotient) := by
      simp only [ranIdem_def, Con.coe_mul, Con.coe_star]
    rw [domIdem_eq_self_of_mem_idempotents (ranIdem_mem_idempotents s), hrcoe] at hr
    exact idem_mul_of_ranIdem_naturalLE (domIdem_mem_idempotents _) hr
  have h2 : s * domIdem (ξ (s : θ.Quotient)) = s := hξ.mul_domIdem_transversal s
  calc s = s * domIdem (ξ (s : θ.Quotient)) := h2.symm
    _ = (domIdem (ξ (ranIdem (s : θ.Quotient))) * s) * domIdem (ξ (s : θ.Quotient)) := by
        rw [h1]
    _ = star (ξ (ranIdem (s : θ.Quotient))) *
          (ξ (ranIdem (s : θ.Quotient)) * s * star (ξ (s : θ.Quotient))) *
          ξ (s : θ.Quotient) := by
        simp only [domIdem_def, mul_assoc]

/-- **Billhardt's embedding theorem (injectivity)** (Lawson Theorem 5.3.5):
`billhardtEmbedding hξ` is an injective homomorphism. -/
theorem billhardtEmbedding_injective (hξ : IsBillhardtTransversal θ ξ) :
    Function.Injective (billhardtEmbedding hξ) := by
  intro q s h
  have hfst : billhardtFunc hξ q = billhardtFunc hξ s := congrArg LambdaSemidirect.fst h
  have hsnd : (q : θ.Quotient) = (s : θ.Quotient) := congrArg LambdaSemidirect.snd h
  rw [billhardtEmbedding_recovery hξ q, billhardtEmbedding_recovery hξ s, hfst, hsnd]

/-- `billhardtEmbedding hξ` is an embedding of congruence normal extensions. -/
theorem billhardtEmbedding_isConNormalExtensionEmbedding (hξ : IsBillhardtTransversal θ ξ) :
    IsConNormalExtensionEmbedding θ
      (LambdaSemidirect.sndCon (lambdaWreathAction (conKernel θ) θ.Quotient))
      (billhardtEmbedding hξ) :=
  isConNormalExtensionEmbedding_of_injective_rel_iff (billhardtEmbedding_injective hξ)
    fun _ _ ↦ (Con.eq (c := θ)).symm

end BillhardtEmbedding

end LambdaWreathAndBillhardt

/-! ### 3. Split Billhardt Congruences and Structure Theorem (Lawson Theorem 5.3.12) -/

section SplitBillhardt

variable {S : Type*} [InverseSemigroup S] {θ : Con S} {ξ : θ.Quotient →ₙ* S}

/-- For a split Billhardt transversal $\xi : S/\theta \to_{\mathrm{n}*} S$, the conjugation
action $t \cdot a = \xi(t) a \xi(t)^*$ of $S/\theta$ on $\mathrm{Ker}\,\theta$ by endomorphisms.
-/
@[expose] def splitBillhardtAction (hξ : IsSplitBillhardtTransversal θ ξ) :
    EndAction θ.Quotient (conKernel θ) where
  act t a :=
    ⟨ξ t * a.1 * star (ξ t), by
      rw [mem_conKernel_iff_coe_mem_idempotents]
      simp only [Con.coe_mul, ← Con.coe_star, hξ.1]
      simpa only [star_star] using
        conj_mem_idempotents (star t) (mem_conKernel_iff_coe_mem_idempotents.mp a.2)⟩
  act_mul t a b := by
    apply Subtype.ext
    change ξ t * (a.1 * b.1) * star (ξ t) =
      (ξ t * a.1 * star (ξ t)) * (ξ t * b.1 * star (ξ t))
    have hdom_le : NaturalLE (domIdem (ξ t * a.1)) (domIdem (ξ t)) := by
      have h1 := hξ.2 (ξ t * a.1)
      have hcoe : ((ξ t * a.1 : S) : θ.Quotient) = t * (a.1 : θ.Quotient) := by
        rw [Con.coe_mul, hξ.1]
      rw [hcoe] at h1
      have h2 : NaturalLE (domIdem (ξ (t * (a.1 : θ.Quotient)))) (domIdem (ξ t)) := by
        rw [← map_domIdem ξ, ← map_domIdem ξ]
        have ha_idem : (a.1 : θ.Quotient) ∈ idempotents θ.Quotient :=
          mem_conKernel_iff_coe_mem_idempotents.mp a.2
        have hdom_q : NaturalLE (domIdem (t * (a.1 : θ.Quotient))) (domIdem t) :=
          (exists_idempotent_mul_iff _ _).mp ⟨(a.1 : θ.Quotient), ha_idem, by
            rw [domIdem_mul_eq, star_eq_self_of_mem_idempotents ha_idem, mul_assoc,
              comm_of_idempotent (domIdem_mem_idempotents t) ha_idem,
              ← mul_assoc, mem_idempotents_iff.mp ha_idem]⟩
        exact mulHom_naturalLE ξ hdom_q
      exact h1.trans h2
    have habsorb : (ξ t * a.1) * domIdem (ξ t) = ξ t * a.1 :=
      mul_idem_of_domIdem_naturalLE (domIdem_mem_idempotents _) hdom_le
    calc ξ t * (a.1 * b.1) * star (ξ t)
        = (ξ t * a.1) * b.1 * star (ξ t) := by simp only [mul_assoc]
      _ = ((ξ t * a.1) * domIdem (ξ t)) * b.1 * star (ξ t) := by rw [habsorb]
      _ = (ξ t * a.1 * star (ξ t)) * (ξ t * b.1 * star (ξ t)) := by
          simp only [domIdem_def, mul_assoc]
  mul_act t u a := by
    apply Subtype.ext
    change ξ (t * u) * a.1 * star (ξ (t * u)) =
      ξ t * (ξ u * a.1 * star (ξ u)) * star (ξ t)
    rw [map_mul, star_mul]
    simp only [mul_assoc]

/-- Coercion of `(splitBillhardtAction hξ).act t a` to `S`. -/
@[simp, grind =] lemma splitBillhardtAction_val (hξ : IsSplitBillhardtTransversal θ ξ)
    (t : θ.Quotient) (a : conKernel θ) :
    ((splitBillhardtAction hξ).act t a : S) = ξ t * a.1 * star (ξ t) := rfl

/-- The conjugation action of $S/\theta$ on $\mathrm{Ker}\,\theta$ induced by a split Billhardt
transversal satisfies (AFR) with respect to $\eta = \theta^\natural|_{\mathrm{Ker}\,\theta}$. -/
theorem splitBillhardtAction_isAFRAction (hξ : IsSplitBillhardtTransversal θ ξ) :
    IsAFRAction (splitBillhardtAction hξ) (conKernelToIdempotents θ) := by
  refine ⟨conKernelToIdempotents_surjective θ, fun a e ↦ ?_⟩
  have hξe_idem : ξ e.1 ∈ idempotents S := mulHom_mem_idempotents ξ e.2
  have hξe_star : star (ξ e.1) = ξ e.1 := star_eq_self_of_mem_idempotents hξe_idem
  constructor
  · intro hact
    have hval : ξ e.1 * a.1 * ξ e.1 = a.1 := by
      simpa only [splitBillhardtAction_val, hξe_star] using congrArg Subtype.val hact
    have hcoe := congrArg (fun x : S ↦ (x : θ.Quotient)) hval
    simp only [Con.coe_mul, hξ.1] at hcoe
    have ha_idem : (a.1 : θ.Quotient) ∈ idempotents θ.Quotient :=
      mem_conKernel_iff_coe_mem_idempotents.mp a.2
    rw [conKernelToIdempotents_apply_val,
      naturalLE_iff_mul_eq_left_of_mem_idempotents ha_idem e.2]
    calc (a.1 : θ.Quotient) * e.1
        = (e.1 * (a.1 : θ.Quotient) * e.1) * e.1 := by rw [hcoe]
      _ = e.1 * (a.1 : θ.Quotient) * (e.1 * e.1) := by simp only [mul_assoc]
      _ = e.1 * (a.1 : θ.Quotient) * e.1 := by rw [mem_idempotents_iff.mp e.2]
      _ = (a.1 : θ.Quotient) := hcoe
  · intro hle
    apply Subtype.ext
    rw [splitBillhardtAction_val, hξe_star]
    have ha_idem : (a.1 : θ.Quotient) ∈ idempotents θ.Quotient :=
      mem_conKernel_iff_coe_mem_idempotents.mp a.2
    have hξa_idem : ξ (a.1 : θ.Quotient) ∈ idempotents S :=
      mulHom_mem_idempotents ξ ha_idem
    have hle_ξ : NaturalLE (ξ (a.1 : θ.Quotient)) (ξ e.1) := mulHom_naturalLE ξ hle
    have hdom : NaturalLE (domIdem a.1) (ξ e.1) := by
      have h1 := hξ.2 a.1
      rw [domIdem_eq_self_of_mem_idempotents hξa_idem] at h1
      exact h1.trans hle_ξ
    have hran : NaturalLE (ranIdem a.1) (ξ e.1) := by
      have h1 := hξ.2 (star a.1)
      rw [domIdem_star, ← Con.coe_star, star_eq_self_of_mem_idempotents ha_idem,
        domIdem_eq_self_of_mem_idempotents hξa_idem] at h1
      exact h1.trans hle_ξ
    have hL : ξ e.1 * a.1 = a.1 := idem_mul_of_ranIdem_naturalLE hξe_idem hran
    have hR : a.1 * ξ e.1 = a.1 := mul_idem_of_domIdem_naturalLE hξe_idem hdom
    rw [hL, hR]

/-- **Split Billhardt structure theorem** (Lawson Theorem 5.3.12):
for any split Billhardt transversal $\xi : S/\theta \to_{\mathrm{n}*} S$, the map
$s \mapsto (s \xi([s]_\theta)^*, [s]_\theta)$ is an isomorphism
$S \simeq^* \mathrm{Ker}\,\theta \bowtie (S/\theta)$ (with inverse $(a, t) \mapsto a \xi(t)$). -/
@[expose] def splitBillhardtEquiv (hξ : IsSplitBillhardtTransversal θ ξ) :
    S ≃* FullRestrictedSemidirect.AFRProduct (splitBillhardtAction hξ)
      (conKernelToIdempotents θ) (splitBillhardtAction_isAFRAction hξ) where
  toFun s :=
    { fst :=
        ⟨s * star (ξ (s : θ.Quotient)), by
          rw [mem_conKernel_iff_coe_mem_idempotents, Con.coe_mul, ← Con.coe_star, hξ.1]
          exact mul_star_self_mem_idempotents (s : θ.Quotient)⟩
      snd := (s : θ.Quotient)
      eps_eq_ran := by
        change ((s * star (ξ (s : θ.Quotient)) : S) : θ.Quotient) = ranIdem (s : θ.Quotient)
        rw [Con.coe_mul, ← Con.coe_star, hξ.1]; rfl }
  invFun x := x.fst.1 * ξ x.snd
  left_inv s := by
    change s * star (ξ (s : θ.Quotient)) * ξ (s : θ.Quotient) = s
    rw [mul_assoc]
    exact hξ.mul_domIdem_transversal s
  right_inv x := by
    have hcoe : ((x.fst.1 * ξ x.snd : S) : θ.Quotient) = x.snd := by
      rw [Con.coe_mul, hξ.1]
      have heps : (x.fst.1 : θ.Quotient) = ranIdem x.snd := x.eps_eq_ran
      rw [heps, ranIdem_mul]
    apply FullRestrictedSemidirect.AFRProduct.ext _ hcoe
    apply Subtype.ext
    change x.fst.1 * ξ x.snd * star (ξ ((x.fst.1 * ξ x.snd : S) : θ.Quotient)) = x.fst.1
    rw [hcoe, mul_assoc]
    have hran_eq : ξ x.snd * star (ξ x.snd) = ξ (ranIdem x.snd) := by
      rw [ranIdem_def, map_mul, map_star]
    rw [hran_eq, ← x.eps_eq_ran]
    have hact := (splitBillhardtAction_isAFRAction hξ).eps_act_self x.fst
    have hval := congrArg Subtype.val hact
    have ha_idem : (x.fst.1 : θ.Quotient) ∈ idempotents θ.Quotient :=
      mem_conKernel_iff_coe_mem_idempotents.mp x.fst.2
    have hξa_idem : ξ (x.fst.1 : θ.Quotient) ∈ idempotents S :=
      mulHom_mem_idempotents ξ ha_idem
    have hξa_star : star (ξ (x.fst.1 : θ.Quotient)) = ξ (x.fst.1 : θ.Quotient) :=
      star_eq_self_of_mem_idempotents hξa_idem
    change ξ (x.fst.1 : θ.Quotient) * x.fst.1 * star (ξ (x.fst.1 : θ.Quotient)) = x.fst.1 at hval
    rw [hξa_star] at hval
    calc x.fst.1 * ξ (x.fst.1 : θ.Quotient)
        = (ξ (x.fst.1 : θ.Quotient) * x.fst.1 * ξ (x.fst.1 : θ.Quotient)) *
            ξ (x.fst.1 : θ.Quotient) := by rw [hval]
      _ = ξ (x.fst.1 : θ.Quotient) * x.fst.1 *
            (ξ (x.fst.1 : θ.Quotient) * ξ (x.fst.1 : θ.Quotient)) := by simp only [mul_assoc]
      _ = ξ (x.fst.1 : θ.Quotient) * x.fst.1 * ξ (x.fst.1 : θ.Quotient) := by
          rw [mem_idempotents_iff.mp hξa_idem]
      _ = x.fst.1 := hval
  map_mul' s₁ s₂ := by
    apply FullRestrictedSemidirect.AFRProduct.ext _ (Con.coe_mul s₁ s₂)
    apply Subtype.ext
    change s₁ * s₂ * star (ξ ((s₁ * s₂ : S) : θ.Quotient)) =
      (s₁ * star (ξ (s₁ : θ.Quotient))) *
        (ξ (s₁ : θ.Quotient) * (s₂ * star (ξ (s₂ : θ.Quotient))) * star (ξ (s₁ : θ.Quotient)))
    rw [Con.coe_mul, map_mul, star_mul]
    calc s₁ * s₂ * (star (ξ (s₂ : θ.Quotient)) * star (ξ (s₁ : θ.Quotient)))
        = (s₁ * domIdem (ξ (s₁ : θ.Quotient))) * s₂ *
            (star (ξ (s₂ : θ.Quotient)) * star (ξ (s₁ : θ.Quotient))) := by
          rw [hξ.mul_domIdem_transversal s₁]
      _ = (s₁ * star (ξ (s₁ : θ.Quotient))) *
            (ξ (s₁ : θ.Quotient) * (s₂ * star (ξ (s₂ : θ.Quotient))) *
              star (ξ (s₁ : θ.Quotient))) := by
          simp only [domIdem_def, mul_assoc]

/-- Coercion of the first component of `splitBillhardtEquiv hξ s` to `S`. -/
@[simp, grind =] lemma splitBillhardtEquiv_apply_fst (hξ : IsSplitBillhardtTransversal θ ξ)
    (s : S) :
    ((splitBillhardtEquiv hξ s).fst : S) = s * star (ξ (s : θ.Quotient)) := rfl

/-- Second component of `splitBillhardtEquiv hξ s`. -/
@[simp, grind =] lemma splitBillhardtEquiv_apply_snd (hξ : IsSplitBillhardtTransversal θ ξ)
    (s : S) :
    (splitBillhardtEquiv hξ s).snd = (s : θ.Quotient) := rfl

/-- `splitBillhardtEquiv hξ` is an isomorphism of normal extensions
$(S, \theta) \xrightarrow{\sim} (\mathrm{Ker}\,\theta \bowtie (S/\theta), \ker \pi_2)$. -/
theorem splitBillhardtEquiv_isConNormalExtensionIso (hξ : IsSplitBillhardtTransversal θ ξ) :
    IsConNormalExtensionIso θ
      (FullRestrictedSemidirect.AFRProduct.sndCon (splitBillhardtAction_isAFRAction hξ))
      (splitBillhardtEquiv hξ) :=
  isConNormalExtensionIso_of_embedding_bijective
    (isConNormalExtensionEmbedding_of_injective_rel_iff
      (splitBillhardtEquiv hξ).injective fun _ _ ↦ (Con.eq (c := θ)).symm)

end SplitBillhardt

/-! ### 4. Houghton's Wreath Product -/

section HoughtonWreath

/-- Principal left ideal $T e = \{x \in T \mid x e = x\}$ of an inverse semigroup $T$ generated
by an idempotent $e \in E(T)$. -/
@[expose] def principalLeftIdeal {T : Type*} [InverseSemigroup T]
    (e : idempotentSubsemigroup T) : Set T :=
  {x : T | x * e.1 = x}

/-- Membership characterization for `PaperLib.InverseSemigroup.principalLeftIdeal`. -/
@[simp, grind =] theorem mem_principalLeftIdeal_iff {T : Type*} [InverseSemigroup T]
    {e : idempotentSubsemigroup T} {x : T} :
    x ∈ principalLeftIdeal e ↔ x * e.1 = x := Iff.rfl

/-- Equivalence with `Semigroup.leftIdeal e.1`. -/
theorem principalLeftIdeal_eq_leftIdeal {T : Type*} [InverseSemigroup T]
    (e : idempotentSubsemigroup T) :
    principalLeftIdeal e = Semigroup.leftIdeal e.1 :=
  Set.ext fun _ ↦ (Semigroup.mem_leftIdeal_iff_mul_eq_of_isIdempotentElem e.2).symm

/-- Uniqueness of the idempotent generator of a principal left ideal $T e$ in an inverse
semigroup $T$. -/
theorem principalLeftIdeal_injective {T : Type*} [InverseSemigroup T] :
    Function.Injective (principalLeftIdeal (T := T)) := by
  intro e f h
  apply Subtype.ext
  have he : e.1 ∈ principalLeftIdeal f := h ▸ e.2
  have hf : f.1 ∈ principalLeftIdeal e := h.symm ▸ f.2
  exact (mem_principalLeftIdeal_iff.mp he).symm.trans
    ((comm_of_idempotent e.2 f.2).trans (mem_principalLeftIdeal_iff.mp hf))

/-- Intersection of principal left ideals: $T e \cap T f = T (e f)$. -/
theorem principalLeftIdeal_inter {T : Type*} [InverseSemigroup T]
    (e f : idempotentSubsemigroup T) :
    principalLeftIdeal e ∩ principalLeftIdeal f = principalLeftIdeal (e * f) := by
  ext x
  simp only [Set.mem_inter_iff, mem_principalLeftIdeal_iff, InverseSubsemigroup.coe_mul]
  constructor
  · rintro ⟨he, hf⟩
    rw [← mul_assoc, he, hf]
  · intro hef
    refine ⟨?_, ?_⟩
    · calc x * e.1 = (x * (e.1 * f.1)) * e.1 := by rw [hef]
        _ = x * (e.1 * (f.1 * e.1)) := by simp only [mul_assoc]
        _ = x * (e.1 * (e.1 * f.1)) := by rw [comm_of_idempotent f.2 e.2]
        _ = x * ((e.1 * e.1) * f.1) := by simp only [mul_assoc]
        _ = x * (e.1 * f.1) := by rw [mem_idempotents_iff.mp e.2]
        _ = x := hef
    · calc x * f.1 = (x * (e.1 * f.1)) * f.1 := by rw [hef]
        _ = x * (e.1 * (f.1 * f.1)) := by simp only [mul_assoc]
        _ = x * (e.1 * f.1) := by rw [mem_idempotents_iff.mp f.2]
        _ = x := hef

/-- Right translation of a principal left ideal: if $x \in T \mathbf{r}(t e)$, then $x t \in T e$.
-/
theorem mul_mem_principalLeftIdeal_of_mem_ranIdem_mul {T : Type*} [InverseSemigroup T]
    {e : idempotentSubsemigroup T} {t x : T}
    (hx : x ∈ principalLeftIdeal ⟨ranIdem (t * e.1), ranIdem_mem_idempotents _⟩) :
    x * t ∈ principalLeftIdeal e := by
  rw [mem_principalLeftIdeal_iff] at hx ⊢
  have hre : ranIdem (t * e.1) * t = t * e.1 := ranIdem_mul_idempotent_mul t e.2
  calc (x * t) * e.1 = x * (t * e.1) := mul_assoc x t e.1
    _ = x * (ranIdem (t * e.1) * t) := by rw [hre]
    _ = (x * ranIdem (t * e.1)) * t := (mul_assoc _ _ _).symm
    _ = x * t := by rw [hx]

/-- The base inverse semigroup $P_{K, T} = \bigcup_{e \in E(T)} K^{T e}$ of Houghton's wreath
product, consisting of pairs $(e, \alpha)$ where $e \in E(T)$ is the unique idempotent generator
of $\mathrm{dom}\,\alpha = T e$ and $\alpha : T e \to K$. -/
@[ext] structure HoughtonBase (K T : Type*) [InverseSemigroup K] [InverseSemigroup T] where
  /-- The unique idempotent generator $e \in E(T)$ of the domain $T e$. -/
  domGen : idempotentSubsemigroup T
  /-- The function $\alpha : T e \to K$ on the principal left ideal $T e$. -/
  toFun : principalLeftIdeal domGen → K

namespace HoughtonBase

section Instances

variable {K T : Type*} [InverseSemigroup K] [InverseSemigroup T]

/-- Equality of `HoughtonBase` elements via generator equality and pointwise equality on the
domain. -/
theorem ext_iff' {α β : HoughtonBase K T} :
    α = β ↔ ∃ h : α.domGen = β.domGen,
      ∀ (x : T) (hx : x ∈ principalLeftIdeal α.domGen),
        α.toFun ⟨x, hx⟩ = β.toFun ⟨x, h ▸ hx⟩ := by
  constructor
  · rintro rfl; exact ⟨rfl, fun _ _ ↦ rfl⟩
  · rcases α with ⟨e, f⟩; rcases β with ⟨e', g⟩
    rintro ⟨h, hfg⟩
    dsimp only at h hfg
    cases h
    congr
    funext ⟨x, hx⟩
    exact hfg x hx

/-- Pointwise multiplication $\alpha \oplus \beta$ on $P_{K, T}$ with domain
$T e \cap T f = T(e f)$. -/
instance instMul : Mul (HoughtonBase K T) where
  mul α β :=
    { domGen := α.domGen * β.domGen
      toFun := fun x ↦
        have hmem : x.1 ∈ principalLeftIdeal α.domGen ∩ principalLeftIdeal β.domGen :=
          (principalLeftIdeal_inter α.domGen β.domGen).symm ▸ x.2
        α.toFun ⟨x.1, hmem.1⟩ * β.toFun ⟨x.1, hmem.2⟩ }

/-- Domain generator of the product `α * β` in `HoughtonBase K T`. -/
@[simp, grind =] lemma mul_domGen (α β : HoughtonBase K T) :
    (α * β).domGen = α.domGen * β.domGen := rfl

/-- Pointwise value of the product `α * β` in `HoughtonBase K T`. -/
lemma mul_toFun (α β : HoughtonBase K T) (x : T)
    (hx : x ∈ principalLeftIdeal (α.domGen * β.domGen))
    (hx1 : x ∈ principalLeftIdeal α.domGen) (hx2 : x ∈ principalLeftIdeal β.domGen) :
    (α * β).toFun ⟨x, hx⟩ = α.toFun ⟨x, hx1⟩ * β.toFun ⟨x, hx2⟩ := rfl

/-- Pointwise involution $\alpha^*$ on $P_{K, T}$ with the same domain $T e$. -/
instance instStar : Star (HoughtonBase K T) where
  star α :=
    { domGen := α.domGen
      toFun := fun x ↦ star (α.toFun x) }

/-- Domain generator of `star α` in `HoughtonBase K T`. -/
@[simp, grind =] lemma star_domGen (α : HoughtonBase K T) : (star α).domGen = α.domGen := rfl

/-- Pointwise value of `star α` in `HoughtonBase K T`. -/
@[simp, grind =] lemma star_toFun (α : HoughtonBase K T) (x : principalLeftIdeal α.domGen) :
    (star α).toFun x = star (α.toFun x) := rfl

/-- Semigroup structure on $P_{K, T}$. -/
instance instSemigroup : Semigroup (HoughtonBase K T) where
  mul_assoc α β γ := ext_iff'.mpr ⟨mul_assoc α.domGen β.domGen γ.domGen, fun x hx ↦ by
    have hmem : x ∈ principalLeftIdeal (α.domGen * β.domGen) ∩ principalLeftIdeal γ.domGen :=
      (principalLeftIdeal_inter (α.domGen * β.domGen) γ.domGen).symm ▸ hx
    have hmem1 : x ∈ principalLeftIdeal α.domGen ∩ principalLeftIdeal β.domGen :=
      (principalLeftIdeal_inter α.domGen β.domGen).symm ▸ hmem.1
    exact mul_assoc (α.toFun ⟨x, hmem1.1⟩) (β.toFun ⟨x, hmem1.2⟩) (γ.toFun ⟨x, hmem.2⟩)⟩

/-- Involutive star-semigroup structure on $P_{K, T}$. -/
instance instStarMul : StarMul (HoughtonBase K T) where
  star_involutive α := ext_iff'.mpr ⟨rfl, fun x hx ↦ star_star (α.toFun ⟨x, hx⟩)⟩
  star_mul α β := ext_iff'.mpr
    ⟨Subtype.ext (InverseSemigroup.comm_of_idempotent α.domGen.2 β.domGen.2), fun x hx ↦ by
      have hmem : x ∈ principalLeftIdeal α.domGen ∩ principalLeftIdeal β.domGen :=
        (principalLeftIdeal_inter α.domGen β.domGen).symm ▸ hx
      exact star_mul (α.toFun ⟨x, hmem.1⟩) (β.toFun ⟨x, hmem.2⟩)⟩

/-- Inverse semigroup structure on $P_{K, T}$. -/
instance instInverseSemigroup : InverseSemigroup (HoughtonBase K T) where
  mul_star_mul_self α := ext_iff'.mpr
    ⟨Subtype.ext (by
      change α.domGen.1 * α.domGen.1 * α.domGen.1 = α.domGen.1
      rw [mem_idempotents_iff.mp α.domGen.2, mem_idempotents_iff.mp α.domGen.2]),
     fun x hx ↦ by
      have hx' : x ∈ principalLeftIdeal α.domGen := by
        rw [mem_principalLeftIdeal_iff] at hx ⊢
        change x * (α.domGen.1 * α.domGen.1 * α.domGen.1) = x at hx
        rwa [mem_idempotents_iff.mp α.domGen.2, mem_idempotents_iff.mp α.domGen.2] at hx
      exact InverseSemigroup.mul_star_mul_self (α.toFun ⟨x, hx'⟩)⟩
  comm_of_idempotent {α β} hα hβ := ext_iff'.mpr
    ⟨Subtype.ext (InverseSemigroup.comm_of_idempotent α.domGen.2 β.domGen.2), fun x hx ↦ by
      have hmem : x ∈ principalLeftIdeal α.domGen ∩ principalLeftIdeal β.domGen :=
        (principalLeftIdeal_inter α.domGen β.domGen).symm ▸ hx
      have hαx : α.toFun ⟨x, hmem.1⟩ * α.toFun ⟨x, hmem.1⟩ = α.toFun ⟨x, hmem.1⟩ := by
        have hxα : x ∈ principalLeftIdeal (α * α).domGen := by
          rw [mul_domGen, ← principalLeftIdeal_inter]; exact ⟨hmem.1, hmem.1⟩
        exact (ext_iff'.mp hα).2 x hxα
      have hβx : β.toFun ⟨x, hmem.2⟩ * β.toFun ⟨x, hmem.2⟩ = β.toFun ⟨x, hmem.2⟩ := by
        have hxβ : x ∈ principalLeftIdeal (β * β).domGen := by
          rw [mul_domGen, ← principalLeftIdeal_inter]; exact ⟨hmem.2, hmem.2⟩
        exact (ext_iff'.mp hβ).2 x hxβ
      exact InverseSemigroup.comm_of_idempotent hαx hβx⟩

end Instances

/-- The domain-generator homomorphism $\varepsilon : P_{K, T} \to_{\mathrm{n}*} E(T)$. -/
@[expose] def epsHom (K T : Type*) [InverseSemigroup K] [InverseSemigroup T] :
    HoughtonBase K T →ₙ* idempotentSubsemigroup T where
  toFun := domGen
  map_mul' _ _ := rfl

/-- Evaluation of `HoughtonBase.epsHom`. -/
@[simp, grind =] lemma epsHom_apply {K T : Type*} [InverseSemigroup K] [InverseSemigroup T]
    (α : HoughtonBase K T) : epsHom K T α = α.domGen := rfl

/-- `epsHom K T` is surjective whenever $K$ is nonempty. -/
theorem epsHom_surjective (K T : Type*) [InverseSemigroup K] [InverseSemigroup T] [Nonempty K] :
    Function.Surjective (epsHom K T) := by
  intro e
  exact ⟨⟨e, fun _ ↦ Classical.arbitrary K⟩, rfl⟩

end HoughtonBase

/-- The canonical left action of $T$ on $P_{K, T}$ by endomorphisms:
$(t \cdot \alpha)(x) = \alpha(x t)$ with domain $(T e) t^* = T \mathbf{r}(t e)$. -/
@[expose] def houghtonAction (K T : Type*) [InverseSemigroup K] [InverseSemigroup T] :
    EndAction T (HoughtonBase K T) where
  act t α :=
    { domGen := ⟨ranIdem (t * α.domGen.1), ranIdem_mem_idempotents _⟩
      toFun := fun x ↦ α.toFun ⟨x.1 * t, mul_mem_principalLeftIdeal_of_mem_ranIdem_mul x.2⟩ }
  act_mul t α β := HoughtonBase.ext_iff'.mpr
    ⟨Subtype.ext (by
      change ranIdem (t * (α.domGen.1 * β.domGen.1)) =
        ranIdem (t * α.domGen.1) * ranIdem (t * β.domGen.1)
      have h1 : ranIdem (t * (α.domGen.1 * β.domGen.1)) =
          t * (α.domGen.1 * β.domGen.1) * star t := by
        rw [ranIdem_mul_eq t (α.domGen.1 * β.domGen.1),
          ranIdem_eq_self_of_mem_idempotents (mul_mem_idempotents α.domGen.2 β.domGen.2)]
      have h2 : ranIdem (t * α.domGen.1) = t * α.domGen.1 * star t := by
        rw [ranIdem_mul_eq t α.domGen.1, ranIdem_eq_self_of_mem_idempotents α.domGen.2]
      have h3 : ranIdem (t * β.domGen.1) = t * β.domGen.1 * star t := by
        rw [ranIdem_mul_eq t β.domGen.1, ranIdem_eq_self_of_mem_idempotents β.domGen.2]
      rw [h1, h2, h3]
      calc t * (α.domGen.1 * β.domGen.1) * star t
          = (t * star t * t) * (α.domGen.1 * β.domGen.1) * star t := by
            rw [InverseSemigroup.mul_star_mul_self]
        _ = t * (((star t * t) * α.domGen.1) * β.domGen.1) * star t := by simp only [mul_assoc]
        _ = t * ((α.domGen.1 * (star t * t)) * β.domGen.1) * star t := by
            rw [InverseSemigroup.comm_of_idempotent (star_mul_self_mem_idempotents t) α.domGen.2]
        _ = (t * α.domGen.1 * star t) * (t * β.domGen.1 * star t) := by simp only [mul_assoc]),
     fun _ _ ↦ rfl⟩
  mul_act t u α := HoughtonBase.ext_iff'.mpr
    ⟨Subtype.ext (by
      change ranIdem (t * u * α.domGen.1) = ranIdem (t * ranIdem (u * α.domGen.1))
      rw [mul_assoc, ranIdem_mul_ranIdem]),
     fun x _ ↦ by
      change α.toFun ⟨x * (t * u), _⟩ = α.toFun ⟨x * t * u, _⟩
      congr 1; apply Subtype.ext; exact (mul_assoc x t u).symm⟩

/-- Domain generator of `(houghtonAction K T).act t α`. -/
@[simp, grind =] lemma houghtonAction_domGen {K T : Type*}
    [InverseSemigroup K] [InverseSemigroup T] (t : T) (α : HoughtonBase K T) :
    ((houghtonAction K T).act t α).domGen.1 = ranIdem (t * α.domGen.1) := rfl

/-- Pointwise evaluation of `(houghtonAction K T).act t α`. -/
lemma houghtonAction_toFun {K T : Type*} [InverseSemigroup K] [InverseSemigroup T]
    (t : T) (α : HoughtonBase K T) (x : T)
    (hx : x ∈ principalLeftIdeal ((houghtonAction K T).act t α).domGen) :
    ((houghtonAction K T).act t α).toFun ⟨x, hx⟩ =
      α.toFun ⟨x * t, mul_mem_principalLeftIdeal_of_mem_ranIdem_mul hx⟩ := rfl

/-- The action of $T$ on $P_{K, T}$ satisfies (AFR) with respect to `HoughtonBase.epsHom K T`
whenever $K$ is nonempty. -/
theorem houghtonAction_isAFRAction (K T : Type*) [InverseSemigroup K] [InverseSemigroup T]
    [Nonempty K] :
    IsAFRAction (houghtonAction K T) (HoughtonBase.epsHom K T) := by
  refine ⟨HoughtonBase.epsHom_surjective K T, fun α e ↦ ?_⟩
  constructor
  · intro hact
    have hdom : ranIdem (e.1 * α.domGen.1) = α.domGen.1 :=
      congrArg (fun β : HoughtonBase K T ↦ β.domGen.1) hact
    rw [ranIdem_eq_self_of_mem_idempotents (mul_mem_idempotents e.2 α.domGen.2)] at hdom
    exact (naturalLE_iff_mul_eq_right_of_mem_idempotents α.domGen.2 e.2).mpr hdom
  · intro hle
    have hmul : e.1 * α.domGen.1 = α.domGen.1 :=
      (naturalLE_iff_mul_eq_right_of_mem_idempotents α.domGen.2 e.2).mp hle
    have hdom : (⟨ranIdem (e.1 * α.domGen.1), ranIdem_mem_idempotents _⟩ :
        idempotentSubsemigroup T) = α.domGen := Subtype.ext <| by
      change ranIdem (e.1 * α.domGen.1) = α.domGen.1
      rw [hmul, ranIdem_eq_self_of_mem_idempotents α.domGen.2]
    refine HoughtonBase.ext_iff'.mpr ⟨hdom, fun x hx ↦ ?_⟩
    have hx' : x ∈ principalLeftIdeal α.domGen := hdom ▸ hx
    have hxe : x * e.1 = x := by
      calc x * e.1 = (x * α.domGen.1) * e.1 := by rw [mem_principalLeftIdeal_iff.mp hx']
        _ = x * (α.domGen.1 * e.1) := mul_assoc _ _ _
        _ = x * α.domGen.1 := by
            rw [InverseSemigroup.comm_of_idempotent α.domGen.2 e.2, hmul]
        _ = x := mem_principalLeftIdeal_iff.mp hx'
    change α.toFun ⟨x * e.1, _⟩ = α.toFun ⟨x, hx'⟩
    congr 1; apply Subtype.ext; exact hxe

/-- *Houghton's wreath product* $K \mathrm{Wr}^H T = P_{K, T} \bowtie T$ (for nonempty $K$). -/
abbrev HoughtonWreath (K T : Type*) [InverseSemigroup K] [InverseSemigroup T]
    [Nonempty K] : Type _ :=
  FullRestrictedSemidirect.AFRProduct (houghtonAction K T) (HoughtonBase.epsHom K T)
    (houghtonAction_isAFRAction K T)

end HoughtonWreath

section SanityExamples

example : IsSplitBillhardtCon (⊥ : Con (PartialPerm (Fin 3))) :=
  isSplitBillhardtCon_bot (PartialPerm (Fin 3))

example :
    ∃ ξ : (⊥ : Con (PartialPerm (Fin 3))).Quotient →ₙ* PartialPerm (Fin 3),
      ∃ hξ : IsSplitBillhardtTransversal (⊥ : Con (PartialPerm (Fin 3))) ξ,
        Function.Injective (billhardtEmbedding hξ) ∧
          Nonempty (PartialPerm (Fin 3) ≃*
            FullRestrictedSemidirect.AFRProduct (splitBillhardtAction hξ)
              (conKernelToIdempotents (⊥ : Con (PartialPerm (Fin 3))))
              (splitBillhardtAction_isAFRAction hξ)) := by
  obtain ⟨ξ, hξ⟩ := isSplitBillhardtCon_bot (PartialPerm (Fin 3))
  exact ⟨ξ, hξ, billhardtEmbedding_injective hξ, ⟨splitBillhardtEquiv hξ⟩⟩

example :
    Nonempty (HoughtonWreath (PartialPerm (Fin 3)) (PartialPerm (Fin 3))) := by
  let e : idempotentSubsemigroup (PartialPerm (Fin 3)) :=
    ⟨1, mem_idempotents_iff.mpr (mul_one (1 : PartialPerm (Fin 3)))⟩
  let α : HoughtonBase (PartialPerm (Fin 3)) (PartialPerm (Fin 3)) :=
    ⟨e, fun _ ↦ 1⟩
  exact ⟨⟨α, 1, by
    change e.1 = ranIdem (1 : PartialPerm (Fin 3))
    simp only [e, ranIdem_def, star_one, mul_one]⟩⟩

end SanityExamples

end PaperLib.InverseSemigroup
