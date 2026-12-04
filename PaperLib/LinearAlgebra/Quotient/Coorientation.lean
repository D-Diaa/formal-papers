/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Quotient.Codisjoint
public import TauCeti.LinearAlgebra.Orientation.Exact.Basic
public import TauCeti.LinearAlgebra.Submodule.Prod

import TauCeti.LinearAlgebra.Ray

/-!
# Coorientations and Ambient Duality on Transverse Intersections

Under standard Lean axioms, this module (in namespace `PaperLib.LinearAlgebra.Quotient`) develops
normal-quotient coorientations on transverse (`Codisjoint`) submodule intersections over strictly
linearly ordered commutative rings:

- **Freeness, finiteness, and rank formulas**
  (`PaperLib.LinearAlgebra.Quotient.free_of_codisjoint_of_free_inf`,
  `PaperLib.LinearAlgebra.Quotient.finrank_quotient_inf_of_codisjoint`,
  `PaperLib.LinearAlgebra.Quotient.finrank_of_codisjoint_of_free_inf`):
  automatic finite freeness of $M, P, Q$ and rank additivity $\mathrm{rank}_R(M / (P \cap Q)) =
  c_1 + c_2$ and $\mathrm{rank}_R(M) = k + c_1 + c_2$ for codisjoint submodules.
- **Intersection coorientations** (`PaperLib.LinearAlgebra.Quotient.coorientInf`): normal-quotient
  coorientations on $M / (P \cap Q)$ for `Codisjoint P Q`, their negation, unit-scaling,
  injectivity, and $(-1)^{c_1 c_2}$ Koszul swap laws.
- **Ambient kernel-orientation duality** (`PaperLib.LinearAlgebra.Quotient.infOfCoorient`): the
  unique induced orientation on $P \cap Q$ from an ambient orientation of $M$ and coorientations of
  $P$ and $Q$, its characterization via `Orientation.ofExact`, its $(-1)^{c_1 c_2}$ swap law, and a
  concrete $\mathbb{Z} \times \mathbb{Z}$ witness where swapping coordinate axes reverses the
  intersection orientation.

## Main definitions

- `PaperLib.LinearAlgebra.Quotient.coorientInf`: induced intersection coorientation on
  $M / (P \cap Q)$ for `Codisjoint P Q`.
- `PaperLib.LinearAlgebra.Quotient.infOfCoorient`: ambient kernel orientation on $P \cap Q$.
- `PaperLib.LinearAlgebra.Quotient.intQuotFstEquiv`,
  `PaperLib.LinearAlgebra.Quotient.intQuotSndEquiv`: canonical projection equivalences
  $(\mathbb{Z} \times \mathbb{Z}) / (\mathbb{Z} \times \{0\}) \simeq_{\mathbb{Z}} \mathbb{Z}$ and
  $(\mathbb{Z} \times \mathbb{Z}) / (\{0\} \times \mathbb{Z}) \simeq_{\mathbb{Z}} \mathbb{Z}$.

## Main results

- `PaperLib.LinearAlgebra.Quotient.free_of_codisjoint_of_free_inf`,
  `PaperLib.LinearAlgebra.Quotient.finite_of_codisjoint_of_finite_inf`,
  `PaperLib.LinearAlgebra.Quotient.free_left_of_codisjoint_of_free_inf`,
  `PaperLib.LinearAlgebra.Quotient.finite_left_of_codisjoint_of_finite_inf`,
  `PaperLib.LinearAlgebra.Quotient.free_right_of_codisjoint_of_free_inf`,
  `PaperLib.LinearAlgebra.Quotient.finite_right_of_codisjoint_of_finite_inf`: freeness and
  finite generation inheritance for $M$, $P$, and $Q$ from $P \cap Q$, $M / P$, and $M / Q$.
- `PaperLib.LinearAlgebra.Quotient.finrank_quotient_inf_of_codisjoint`,
  `PaperLib.LinearAlgebra.Quotient.finrank_of_codisjoint_of_free_inf`,
  `PaperLib.LinearAlgebra.Quotient.finrank_left_of_codisjoint_of_free_inf`,
  `PaperLib.LinearAlgebra.Quotient.finrank_right_of_codisjoint_of_free_inf`: rank formulas
  $\mathrm{rank}_R(M / (P \cap Q)) = c_1 + c_2$, $\mathrm{rank}_R(M) = k + c_1 + c_2$,
  $\mathrm{rank}_R(P) = k + c_2$, and $\mathrm{rank}_R(Q) = k + c_1$ for codisjoint submodules.
- `PaperLib.LinearAlgebra.Quotient.coorientInf_comm`: the $(-1)^{c_1 c_2}$ Koszul swap law for
  intersection coorientations.
- `PaperLib.LinearAlgebra.Quotient.infOfCoorient_eq_iff`,
  `PaperLib.LinearAlgebra.Quotient.infOfCoorient_comm`,
  `PaperLib.LinearAlgebra.Quotient.map_infOfCoorient_fst_snd_int`: characterization and
  $(-1)^{c_1 c_2}$ swap law for ambient kernel orientations, plus a strict sign-reversal witness on
  $\mathbb{Z} \times \mathbb{Z}$.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. II
  (Linear Algebra) & Ch. III (Exterior Algebras), ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. III (Modules) & Ch.
  XIX (Alternating Forms), doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [J. Lee, *Introduction to Smooth Manifolds*][lee2012] (2012), Springer New York, Ch. 15
  (Orientations), doi:10.1007/978-1-4419-9982-5.
-/

public section

open Module

namespace PaperLib.LinearAlgebra.Quotient

/-! ### 1. Freeness, Finiteness, and Rank Formulas for Codisjoint Submodules -/

section CodisjointFreeFinite

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma nonempty_equiv_prod_of_exact {A B C : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    [Module.Free R C] : Nonempty (B ≃ₗ[R] A × C) :=
  ⟨(hfg.splitSurjectiveEquiv hf
    ⟨_, (Module.projective_lifting_property g .id hg).choose_spec⟩).1⟩

private lemma exact_inclusion_mkQ_comp_subtype (P Q : Submodule R M) :
    Function.Exact (Submodule.inclusion (inf_le_left : P ⊓ Q ≤ P)) (Q.mkQ ∘ₗ P.subtype) := by
  intro ⟨p, hp⟩
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, Set.mem_range, Subtype.exists]
  exact ⟨fun hq ↦ ⟨p, ⟨hp, hq⟩, rfl⟩, fun ⟨x, hx, hxp⟩ ↦ by cases hxp; exact hx.2⟩

private lemma surjective_mkQ_comp_subtype {P Q : Submodule R M} (hPQ : Codisjoint P Q) :
    Function.Surjective (Q.mkQ ∘ₗ P.subtype) := by
  intro q
  obtain ⟨m, rfl⟩ := Q.mkQ_surjective q
  have hm : m ∈ P ⊔ Q := by rw [codisjoint_iff.mp hPQ]; trivial
  rcases Submodule.mem_sup.mp hm with ⟨p, hp, y, hy, rfl⟩
  exact ⟨⟨p, hp⟩, by simp [(Submodule.Quotient.mk_eq_zero Q).mpr hy]⟩

/-- If $P, Q \le M$ are codisjoint with $M / P$, $M / Q$, and $P \cap Q$ free over $R$, then $M$ is
a free $R$-module. -/
theorem free_of_codisjoint_of_free_inf {P Q : Submodule R M} (hPQ : Codisjoint P Q)
    [Module.Free R (M ⧸ P)] [Module.Free R (M ⧸ Q)] [Module.Free R ↥(P ⊓ Q)] :
    Module.Free R M := by
  let : Module.Free R (M ⧸ (P ⊓ Q)) :=
    Module.Free.of_equiv (Submodule.quotientInfEquivProdQuotient hPQ).symm
  obtain ⟨eM⟩ := nonempty_equiv_prod_of_exact (R := R) (Submodule.injective_subtype (P ⊓ Q))
    (LinearMap.exact_subtype_mkQ (P ⊓ Q)) (P ⊓ Q).mkQ_surjective
  exact Module.Free.of_equiv eM.symm

/-- If $P, Q \le M$ are codisjoint with $M / P$, $M / Q$, and $P \cap Q$ finitely generated over
$R$, then $M$ is finitely generated. -/
theorem finite_of_codisjoint_of_finite_inf {P Q : Submodule R M} (hPQ : Codisjoint P Q)
    [Module.Finite R (M ⧸ P)] [Module.Finite R (M ⧸ Q)] [Module.Finite R ↥(P ⊓ Q)] :
    Module.Finite R M := by
  let : Module.Finite R (M ⧸ (P ⊓ Q)) :=
    Module.Finite.equiv (Submodule.quotientInfEquivProdQuotient hPQ).symm
  exact Module.Finite.of_submodule_quotient (P ⊓ Q)

/-- For codisjoint submodules $P, Q \le M$ with finite free quotients $M / P$ and $M / Q$ of ranks
$c_1$ and $c_2$ over a nontrivial commutative ring $R$, the quotient $M / (P \cap Q)$ has rank
$c_1 + c_2$. -/
theorem finrank_quotient_inf_of_codisjoint [Nontrivial R] {P Q : Submodule R M}
    (hPQ : Codisjoint P Q) [Module.Free R (M ⧸ P)] [Module.Finite R (M ⧸ P)]
    [Module.Free R (M ⧸ Q)] [Module.Finite R (M ⧸ Q)]
    {c₁ c₂ : ℕ} (hc₁ : finrank R (M ⧸ P) = c₁) (hc₂ : finrank R (M ⧸ Q) = c₂) :
    finrank R (M ⧸ (P ⊓ Q)) = c₁ + c₂ := by
  rw [(Submodule.quotientInfEquivProdQuotient hPQ).finrank_eq, Module.finrank_prod, hc₁, hc₂]

/-- Rank additivity $\mathrm{rank}_R(M) = k + c_1 + c_2$ for codisjoint submodules with finite
free quotients and intersection over a nontrivial commutative ring $R$. -/
theorem finrank_of_codisjoint_of_free_inf [Nontrivial R] {P Q : Submodule R M}
    (hPQ : Codisjoint P Q) [Module.Free R (M ⧸ P)] [Module.Finite R (M ⧸ P)]
    [Module.Free R (M ⧸ Q)] [Module.Finite R (M ⧸ Q)]
    [Module.Free R ↥(P ⊓ Q)] [Module.Finite R ↥(P ⊓ Q)]
    {k c₁ c₂ : ℕ} (hk : finrank R ↥(P ⊓ Q) = k)
    (hc₁ : finrank R (M ⧸ P) = c₁) (hc₂ : finrank R (M ⧸ Q) = c₂) :
    finrank R M = k + c₁ + c₂ := by
  let eInf := Submodule.quotientInfEquivProdQuotient hPQ
  let : Module.Free R (M ⧸ (P ⊓ Q)) := Module.Free.of_equiv eInf.symm
  let : Module.Finite R (M ⧸ (P ⊓ Q)) := Module.Finite.equiv eInf.symm
  obtain ⟨eM⟩ := nonempty_equiv_prod_of_exact (R := R) (Submodule.injective_subtype (P ⊓ Q))
    (LinearMap.exact_subtype_mkQ (P ⊓ Q)) (P ⊓ Q).mkQ_surjective
  rw [eM.finrank_eq, Module.finrank_prod, hk, finrank_quotient_inf_of_codisjoint hPQ hc₁ hc₂]
  omega

/-- If $P, Q \le M$ are codisjoint with $M / Q$ and $P \cap Q$ free over $R$, then $P$ is free. -/
theorem free_left_of_codisjoint_of_free_inf {P Q : Submodule R M} (hPQ : Codisjoint P Q)
    [Module.Free R (M ⧸ Q)] [Module.Free R ↥(P ⊓ Q)] : Module.Free R P := by
  obtain ⟨eP⟩ := nonempty_equiv_prod_of_exact (R := R)
    (Submodule.inclusion_injective (inf_le_left : P ⊓ Q ≤ P))
    (exact_inclusion_mkQ_comp_subtype P Q) (surjective_mkQ_comp_subtype hPQ)
  exact Module.Free.of_equiv eP.symm

/-- If $P, Q \le M$ are codisjoint with $M / Q$ and $P \cap Q$ finitely generated, then $P$ is
finitely generated. -/
theorem finite_left_of_codisjoint_of_finite_inf {P Q : Submodule R M} (hPQ : Codisjoint P Q)
    [Module.Finite R (M ⧸ Q)] [Module.Finite R ↥(P ⊓ Q)] : Module.Finite R P :=
  Module.Finite.of_exact (exact_inclusion_mkQ_comp_subtype P Q) (surjective_mkQ_comp_subtype hPQ)

/-- Rank formula $\mathrm{rank}_R(P) = k + c_2$ for codisjoint submodules over a nontrivial
commutative ring $R$. -/
theorem finrank_left_of_codisjoint_of_free_inf [Nontrivial R] {P Q : Submodule R M}
    (hPQ : Codisjoint P Q) [Module.Free R (M ⧸ Q)] [Module.Finite R (M ⧸ Q)]
    [Module.Free R ↥(P ⊓ Q)] [Module.Finite R ↥(P ⊓ Q)]
    {k c₂ : ℕ} (hk : finrank R ↥(P ⊓ Q) = k) (hc₂ : finrank R (M ⧸ Q) = c₂) :
    finrank R P = k + c₂ := by
  obtain ⟨eP⟩ := nonempty_equiv_prod_of_exact (R := R)
    (Submodule.inclusion_injective (inf_le_left : P ⊓ Q ≤ P))
    (exact_inclusion_mkQ_comp_subtype P Q) (surjective_mkQ_comp_subtype hPQ)
  rw [eP.finrank_eq, Module.finrank_prod, hk, hc₂]

/-- If $P, Q \le M$ are codisjoint with $M / P$ and $P \cap Q$ free over $R$, then $Q$ is free. -/
theorem free_right_of_codisjoint_of_free_inf {P Q : Submodule R M} (hPQ : Codisjoint P Q)
    [Module.Free R (M ⧸ P)] [Module.Free R ↥(P ⊓ Q)] : Module.Free R Q := by
  let : Module.Free R ↥(Q ⊓ P) :=
    Module.Free.of_equiv (LinearEquiv.ofEq (P ⊓ Q) (Q ⊓ P) (inf_comm P Q))
  exact free_left_of_codisjoint_of_free_inf hPQ.symm

/-- If $P, Q \le M$ are codisjoint with $M / P$ and $P \cap Q$ finitely generated, then $Q$ is
finitely generated. -/
theorem finite_right_of_codisjoint_of_finite_inf {P Q : Submodule R M} (hPQ : Codisjoint P Q)
    [Module.Finite R (M ⧸ P)] [Module.Finite R ↥(P ⊓ Q)] : Module.Finite R Q := by
  let : Module.Finite R ↥(Q ⊓ P) :=
    Module.Finite.equiv (LinearEquiv.ofEq (P ⊓ Q) (Q ⊓ P) (inf_comm P Q))
  exact finite_left_of_codisjoint_of_finite_inf hPQ.symm

/-- Rank formula $\mathrm{rank}_R(Q) = k + c_1$ for codisjoint submodules over a nontrivial
commutative ring $R$. -/
theorem finrank_right_of_codisjoint_of_free_inf [Nontrivial R] {P Q : Submodule R M}
    (hPQ : Codisjoint P Q) [Module.Free R (M ⧸ P)] [Module.Finite R (M ⧸ P)]
    [Module.Free R ↥(P ⊓ Q)] [Module.Finite R ↥(P ⊓ Q)]
    {k c₁ : ℕ} (hk : finrank R ↥(P ⊓ Q) = k) (hc₁ : finrank R (M ⧸ P) = c₁) :
    finrank R Q = k + c₁ := by
  let eInf := LinearEquiv.ofEq (P ⊓ Q) (Q ⊓ P) (inf_comm P Q)
  let : Module.Free R ↥(Q ⊓ P) := Module.Free.of_equiv eInf
  let : Module.Finite R ↥(Q ⊓ P) := Module.Finite.equiv eInf
  exact finrank_left_of_codisjoint_of_free_inf hPQ.symm (eInf.finrank_eq.symm.trans hk) hc₁

end CodisjointFreeFinite

/-! ### 2. Coorientations and Ambient Duality on Transverse Intersections -/

section HelperKerOfExact

variable {R M A B C : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  {f : A →ₗ[R] B} {g : B →ₗ[R] C} {m n n' : ℕ}
  (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
  [Module.Free R A] [Module.Finite R A] [Module.Free R C] [Module.Finite R C]

private lemma injective_of_map_neg {N ι' : Type*} [AddCommGroup N] [Module R N] {k : ℕ}
    [Module.Free R M] [Module.Finite R M] (hk : finrank R M = k)
    {F : Orientation R M (Fin k) → Orientation R N ι'} (hF : ∀ o, F (-o) = -F o) :
    Function.Injective F := by
  intro o₁ o₂ h
  let b := finBasisOfFinrankEq R M hk
  rcases b.orientation_eq_or_eq_neg o₁ with rfl | rfl <;>
    rcases b.orientation_eq_or_eq_neg o₂ with rfl | rfl
  · rfl
  · rw [hF] at h
    exact absurd h (Module.Ray.ne_neg_self _)
  · rw [hF] at h
    exact absurd h.symm (Module.Ray.ne_neg_self _)
  · rfl

private lemma kerOfExact_units_smul_right (u : Rˣ) (q : Orientation R B (Fin (m + n)))
    (p : Orientation R C (Fin n)) (hm : finrank R A = m) (hn : finrank R C = n) :
    Orientation.kerOfExact hf hfg hg q (u • p) hm hn =
      u • Orientation.kerOfExact hf hfg hg q p hm hn :=
  Module.Ray.units_smul_of_map_neg (F := fun p' ↦ Orientation.kerOfExact hf hfg hg q p' hm hn)
    (fun p' ↦ Orientation.kerOfExact_neg_right hf hfg hg q p' hm hn) u p

private lemma kerOfExact_reindex_right (hnn' : n = n') (q : Orientation R B (Fin (m + n)))
    (p : Orientation R C (Fin n')) (hm : finrank R A = m) (hn : finrank R C = n') :
    Orientation.kerOfExact hf hfg hg q (Orientation.reindex R C (finCongr hnn'.symm) p)
        hm (hn.trans hnn'.symm) =
      Orientation.kerOfExact hf hfg hg
        (Orientation.reindex R B (finCongr (congrArg (m + ·) hnn')) q) p hm hn := by
  subst hnn'
  simp

end HelperKerOfExact

section Coorientation

variable {R M : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] {P Q : Submodule R M} (hPQ : Codisjoint P Q)
  [Module.Free R (M ⧸ P)] [Module.Finite R (M ⧸ P)]
  [Module.Free R (M ⧸ Q)] [Module.Finite R (M ⧸ Q)] {c₁ c₂ k : ℕ}

/-- The induced intersection coorientation $\nu_P \sqcap_{P, Q} \nu_Q$ on $M / (P \cap Q)$ for
codisjoint submodules $P, Q \le M$ whose quotients $M / P$ and $M / Q$ are finite free of ranks
$c_1$ and $c_2$, defined via `Submodule.quotientInfEquivProdQuotient` and `Orientation.prod`. -/
noncomputable def coorientInf (νP : Orientation R (M ⧸ P) (Fin c₁))
    (νQ : Orientation R (M ⧸ Q) (Fin c₂))
    (hc₁ : finrank R (M ⧸ P) = c₁) (hc₂ : finrank R (M ⧸ Q) = c₂) :
    Orientation R (M ⧸ (P ⊓ Q)) (Fin (c₁ + c₂)) :=
  Orientation.map (Fin (c₁ + c₂)) (Submodule.quotientInfEquivProdQuotient hPQ).symm
    (Orientation.prod νP νQ hc₁ hc₂)

/-- Definitional formula for `PaperLib.LinearAlgebra.Quotient.coorientInf`. -/
theorem coorientInf_def (νP : Orientation R (M ⧸ P) (Fin c₁))
    (νQ : Orientation R (M ⧸ Q) (Fin c₂))
    (hc₁ : finrank R (M ⧸ P) = c₁) (hc₂ : finrank R (M ⧸ Q) = c₂) :
    coorientInf hPQ νP νQ hc₁ hc₂ =
      Orientation.map (Fin (c₁ + c₂)) (Submodule.quotientInfEquivProdQuotient hPQ).symm
        (Orientation.prod νP νQ hc₁ hc₂) := by
  rfl

/-- Negating $\nu_P$ negates `PaperLib.LinearAlgebra.Quotient.coorientInf`. -/
@[simp, grind =]
theorem coorientInf_neg_left (νP : Orientation R (M ⧸ P) (Fin c₁))
    (νQ : Orientation R (M ⧸ Q) (Fin c₂))
    (hc₁ : finrank R (M ⧸ P) = c₁) (hc₂ : finrank R (M ⧸ Q) = c₂) :
    coorientInf hPQ (-νP) νQ hc₁ hc₂ = -coorientInf hPQ νP νQ hc₁ hc₂ := by
  rw [coorientInf_def, Orientation.prod_neg_left, Orientation.map_neg, ← coorientInf_def]

/-- Negating $\nu_Q$ negates `PaperLib.LinearAlgebra.Quotient.coorientInf`. -/
@[simp, grind =]
theorem coorientInf_neg_right (νP : Orientation R (M ⧸ P) (Fin c₁))
    (νQ : Orientation R (M ⧸ Q) (Fin c₂))
    (hc₁ : finrank R (M ⧸ P) = c₁) (hc₂ : finrank R (M ⧸ Q) = c₂) :
    coorientInf hPQ νP (-νQ) hc₁ hc₂ = -coorientInf hPQ νP νQ hc₁ hc₂ := by
  rw [coorientInf_def, Orientation.prod_neg_right, Orientation.map_neg, ← coorientInf_def]

/-- Simultaneously negating both coorientations preserves
`PaperLib.LinearAlgebra.Quotient.coorientInf`. -/
theorem coorientInf_neg_neg (νP : Orientation R (M ⧸ P) (Fin c₁))
    (νQ : Orientation R (M ⧸ Q) (Fin c₂))
    (hc₁ : finrank R (M ⧸ P) = c₁) (hc₂ : finrank R (M ⧸ Q) = c₂) :
    coorientInf hPQ (-νP) (-νQ) hc₁ hc₂ = coorientInf hPQ νP νQ hc₁ hc₂ := by
  rw [coorientInf_neg_left, coorientInf_neg_right, Module.Ray.neg_neg]

/-- Scaling $\nu_P$ by a unit $u \in R^\times$ scales
`PaperLib.LinearAlgebra.Quotient.coorientInf` by $u$. -/
@[simp, grind =]
theorem coorientInf_units_smul_left (u : Rˣ) (νP : Orientation R (M ⧸ P) (Fin c₁))
    (νQ : Orientation R (M ⧸ Q) (Fin c₂))
    (hc₁ : finrank R (M ⧸ P) = c₁) (hc₂ : finrank R (M ⧸ Q) = c₂) :
    coorientInf hPQ (u • νP) νQ hc₁ hc₂ = u • coorientInf hPQ νP νQ hc₁ hc₂ :=
  Module.Ray.units_smul_of_map_neg (F := fun o ↦ coorientInf hPQ o νQ hc₁ hc₂)
    (fun o ↦ coorientInf_neg_left hPQ o νQ hc₁ hc₂) u νP

/-- Scaling $\nu_Q$ by a unit $u \in R^\times$ scales
`PaperLib.LinearAlgebra.Quotient.coorientInf` by $u$. -/
@[simp, grind =]
theorem coorientInf_units_smul_right (u : Rˣ) (νP : Orientation R (M ⧸ P) (Fin c₁))
    (νQ : Orientation R (M ⧸ Q) (Fin c₂))
    (hc₁ : finrank R (M ⧸ P) = c₁) (hc₂ : finrank R (M ⧸ Q) = c₂) :
    coorientInf hPQ νP (u • νQ) hc₁ hc₂ = u • coorientInf hPQ νP νQ hc₁ hc₂ :=
  Module.Ray.units_smul_of_map_neg (F := fun o ↦ coorientInf hPQ νP o hc₁ hc₂)
    (fun o ↦ coorientInf_neg_right hPQ νP o hc₁ hc₂) u νQ

/-- `PaperLib.LinearAlgebra.Quotient.coorientInf` is injective in $\nu_P$. -/
theorem coorientInf_left_injective (νQ : Orientation R (M ⧸ Q) (Fin c₂))
    (hc₁ : finrank R (M ⧸ P) = c₁) (hc₂ : finrank R (M ⧸ Q) = c₂) :
    Function.Injective fun νP : Orientation R (M ⧸ P) (Fin c₁) ↦
      coorientInf hPQ νP νQ hc₁ hc₂ :=
  injective_of_map_neg hc₁ fun o ↦ coorientInf_neg_left hPQ o νQ hc₁ hc₂

/-- `PaperLib.LinearAlgebra.Quotient.coorientInf` is injective in $\nu_Q$. -/
theorem coorientInf_right_injective (νP : Orientation R (M ⧸ P) (Fin c₁))
    (hc₁ : finrank R (M ⧸ P) = c₁) (hc₂ : finrank R (M ⧸ Q) = c₂) :
    Function.Injective fun νQ : Orientation R (M ⧸ Q) (Fin c₂) ↦
      coorientInf hPQ νP νQ hc₁ hc₂ :=
  injective_of_map_neg hc₂ fun o ↦ coorientInf_neg_right hPQ νP o hc₁ hc₂

/-- Injectivity equivalence for the first coorientation argument of
`PaperLib.LinearAlgebra.Quotient.coorientInf`. -/
@[simp, grind =]
theorem coorientInf_inj_left {νP νP' : Orientation R (M ⧸ P) (Fin c₁)}
    (νQ : Orientation R (M ⧸ Q) (Fin c₂))
    (hc₁ : finrank R (M ⧸ P) = c₁) (hc₂ : finrank R (M ⧸ Q) = c₂) :
    coorientInf hPQ νP νQ hc₁ hc₂ = coorientInf hPQ νP' νQ hc₁ hc₂ ↔ νP = νP' :=
  (coorientInf_left_injective hPQ νQ hc₁ hc₂).eq_iff

/-- Injectivity equivalence for the second coorientation argument of
`PaperLib.LinearAlgebra.Quotient.coorientInf`. -/
@[simp, grind =]
theorem coorientInf_inj_right (νP : Orientation R (M ⧸ P) (Fin c₁))
    {νQ νQ' : Orientation R (M ⧸ Q) (Fin c₂)}
    (hc₁ : finrank R (M ⧸ P) = c₁) (hc₂ : finrank R (M ⧸ Q) = c₂) :
    coorientInf hPQ νP νQ hc₁ hc₂ = coorientInf hPQ νP νQ' hc₁ hc₂ ↔ νQ = νQ' :=
  (coorientInf_right_injective hPQ νP hc₁ hc₂).eq_iff

/-- **Koszul intersection-swap law for coorientations.** Under the canonical quotient isomorphism
$M / (P \cap Q) \xrightarrow{\sim} M / (Q \cap P)$ induced by $P \cap Q = Q \cap P$, exchanging two
codisjoint submodules $P$ and $Q$ of codimensions $c_1$ and $c_2$ multiplies their induced
intersection coorientation by $(-1)^{c_1 c_2}$. -/
theorem coorientInf_comm (νP : Orientation R (M ⧸ P) (Fin c₁))
    (νQ : Orientation R (M ⧸ Q) (Fin c₂))
    (hc₁ : finrank R (M ⧸ P) = c₁) (hc₂ : finrank R (M ⧸ Q) = c₂) :
    Orientation.map (Fin (c₁ + c₂))
        (Submodule.quotEquivOfEq (P ⊓ Q) (Q ⊓ P) (inf_comm P Q))
        (coorientInf hPQ νP νQ hc₁ hc₂) =
      (-1 : Rˣ) ^ (c₁ * c₂) •
        Orientation.reindex R (M ⧸ (Q ⊓ P)) (finCongr (add_comm c₂ c₁))
          (coorientInf hPQ.symm νQ νP hc₂ hc₁) := by
  rw [coorientInf_def, coorientInf_def, ← Orientation.map_trans]
  -- Step 1: Identify `κ ∘ Ξ_{P, Q}⁻¹` with `Ξ_{Q, P}⁻¹ ∘ swap` via their inverses on cosets.
  have heq :
      (Submodule.quotientInfEquivProdQuotient hPQ).symm.trans
          (Submodule.quotEquivOfEq (P ⊓ Q) (Q ⊓ P) (inf_comm P Q)) =
        (LinearEquiv.prodComm R (M ⧸ P) (M ⧸ Q)).trans
          (Submodule.quotientInfEquivProdQuotient hPQ.symm).symm := by
    apply LinearEquiv.symm_bijective.injective
    refine LinearEquiv.ext fun x ↦ Quotient.inductionOn' x fun m ↦ ?_
    change Submodule.quotientInfEquivProdQuotient hPQ
        ((Submodule.quotEquivOfEq (P ⊓ Q) (Q ⊓ P) (inf_comm P Q)).symm
          (Submodule.Quotient.mk m)) =
      (LinearEquiv.prodComm R (M ⧸ P) (M ⧸ Q)).symm
        (Submodule.quotientInfEquivProdQuotient hPQ.symm (Submodule.Quotient.mk m))
    have hsymm :
        (Submodule.quotEquivOfEq (P ⊓ Q) (Q ⊓ P) (inf_comm P Q)).symm
            (Submodule.Quotient.mk m) =
          Submodule.Quotient.mk m :=
      (Submodule.quotEquivOfEq (P ⊓ Q) (Q ⊓ P) (inf_comm P Q)).symm_apply_eq.mpr rfl
    rw [hsymm, Submodule.quotientInfEquivProdQuotient_mk,
      Submodule.quotientInfEquivProdQuotient_mk]
    rfl
  -- Step 2: Apply the product-swap Koszul sign law `Orientation.map_prodComm_prod`.
  rw [heq, Orientation.map_trans, Orientation.map_prodComm_prod, Orientation.map_units_smul,
    Orientation.map_reindex]

/-- When $c_1 c_2$ is even, exchanging $P$ and $Q$ preserves
`PaperLib.LinearAlgebra.Quotient.coorientInf` up to canonical quotient and index
identifications. -/
theorem coorientInf_comm_of_even (νP : Orientation R (M ⧸ P) (Fin c₁))
    (νQ : Orientation R (M ⧸ Q) (Fin c₂))
    (hc₁ : finrank R (M ⧸ P) = c₁) (hc₂ : finrank R (M ⧸ Q) = c₂) (heven : Even (c₁ * c₂)) :
    Orientation.map (Fin (c₁ + c₂))
        (Submodule.quotEquivOfEq (P ⊓ Q) (Q ⊓ P) (inf_comm P Q))
        (coorientInf hPQ νP νQ hc₁ hc₂) =
      Orientation.reindex R (M ⧸ (Q ⊓ P)) (finCongr (add_comm c₂ c₁))
        (coorientInf hPQ.symm νQ νP hc₂ hc₁) := by
  rw [coorientInf_comm, heven.neg_one_pow, one_smul]

variable [Module.Free R ↥(P ⊓ Q)] [Module.Finite R ↥(P ⊓ Q)]

/-- Given codisjoint submodules $P, Q \le M$ whose quotients $M / P$, $M / Q$ are finite free of
ranks $c_1, c_2$ and whose intersection $P \cap Q$ is finite free of rank $k$, an ambient
orientation $o_M$ of $M$ and coorientations $\nu_P, \nu_Q$ induce the unique kernel orientation
`PaperLib.LinearAlgebra.Quotient.infOfCoorient` on $P \cap Q$ along
$0 \to P \cap Q \to M \to M / (P \cap Q) \to 0$. -/
noncomputable def infOfCoorient (oM : Orientation R M (Fin (k + (c₁ + c₂))))
    (νP : Orientation R (M ⧸ P) (Fin c₁)) (νQ : Orientation R (M ⧸ Q) (Fin c₂))
    (hk : finrank R ↥(P ⊓ Q) = k) (hc₁ : finrank R (M ⧸ P) = c₁)
    (hc₂ : finrank R (M ⧸ Q) = c₂) :
    Orientation R ↥(P ⊓ Q) (Fin k) :=
  let : Module.Free R (M ⧸ (P ⊓ Q)) :=
    Module.Free.of_equiv (Submodule.quotientInfEquivProdQuotient hPQ).symm
  let : Module.Finite R (M ⧸ (P ⊓ Q)) :=
    Module.Finite.equiv (Submodule.quotientInfEquivProdQuotient hPQ).symm
  Orientation.kerOfExact (Submodule.injective_subtype (P ⊓ Q))
    (LinearMap.exact_subtype_mkQ (P ⊓ Q)) (P ⊓ Q).mkQ_surjective oM
    (coorientInf hPQ νP νQ hc₁ hc₂) hk (finrank_quotient_inf_of_codisjoint hPQ hc₁ hc₂)

/-- Definitional formula for `PaperLib.LinearAlgebra.Quotient.infOfCoorient`. -/
theorem infOfCoorient_def (oM : Orientation R M (Fin (k + (c₁ + c₂))))
    (νP : Orientation R (M ⧸ P) (Fin c₁)) (νQ : Orientation R (M ⧸ Q) (Fin c₂))
    (hk : finrank R ↥(P ⊓ Q) = k) (hc₁ : finrank R (M ⧸ P) = c₁)
    (hc₂ : finrank R (M ⧸ Q) = c₂) :
    let : Module.Free R (M ⧸ (P ⊓ Q)) :=
      Module.Free.of_equiv (Submodule.quotientInfEquivProdQuotient hPQ).symm
    let : Module.Finite R (M ⧸ (P ⊓ Q)) :=
      Module.Finite.equiv (Submodule.quotientInfEquivProdQuotient hPQ).symm
    infOfCoorient hPQ oM νP νQ hk hc₁ hc₂ =
      Orientation.kerOfExact (Submodule.injective_subtype (P ⊓ Q))
        (LinearMap.exact_subtype_mkQ (P ⊓ Q)) (P ⊓ Q).mkQ_surjective oM
        (coorientInf hPQ νP νQ hc₁ hc₂) hk (finrank_quotient_inf_of_codisjoint hPQ hc₁ hc₂) := by
  intro _ _
  rfl

/-- Combining `PaperLib.LinearAlgebra.Quotient.infOfCoorient` with
`PaperLib.LinearAlgebra.Quotient.coorientInf` along $0 \to P \cap Q \to M \to M / (P \cap Q) \to 0$
recovers the ambient orientation $o_M$. -/
@[simp]
theorem ofExact_infOfCoorient (oM : Orientation R M (Fin (k + (c₁ + c₂))))
    (νP : Orientation R (M ⧸ P) (Fin c₁)) (νQ : Orientation R (M ⧸ Q) (Fin c₂))
    (hk : finrank R ↥(P ⊓ Q) = k) (hc₁ : finrank R (M ⧸ P) = c₁)
    (hc₂ : finrank R (M ⧸ Q) = c₂) :
    let : Module.Free R (M ⧸ (P ⊓ Q)) :=
      Module.Free.of_equiv (Submodule.quotientInfEquivProdQuotient hPQ).symm
    let : Module.Finite R (M ⧸ (P ⊓ Q)) :=
      Module.Finite.equiv (Submodule.quotientInfEquivProdQuotient hPQ).symm
    Orientation.ofExact (Submodule.injective_subtype (P ⊓ Q))
        (LinearMap.exact_subtype_mkQ (P ⊓ Q)) (P ⊓ Q).mkQ_surjective
        (infOfCoorient hPQ oM νP νQ hk hc₁ hc₂) (coorientInf hPQ νP νQ hc₁ hc₂) hk
        (finrank_quotient_inf_of_codisjoint hPQ hc₁ hc₂) = oM := by
  intro _ _
  exact Orientation.ofExact_kerOfExact _ _ _ _ _ _ _

/-- `PaperLib.LinearAlgebra.Quotient.infOfCoorient` recovers $o_I$ from the short exact
orientation of $o_I$ and `PaperLib.LinearAlgebra.Quotient.coorientInf`. -/
@[simp]
theorem infOfCoorient_ofExact (oI : Orientation R ↥(P ⊓ Q) (Fin k))
    (νP : Orientation R (M ⧸ P) (Fin c₁)) (νQ : Orientation R (M ⧸ Q) (Fin c₂))
    (hk : finrank R ↥(P ⊓ Q) = k) (hc₁ : finrank R (M ⧸ P) = c₁)
    (hc₂ : finrank R (M ⧸ Q) = c₂) :
    let : Module.Free R (M ⧸ (P ⊓ Q)) :=
      Module.Free.of_equiv (Submodule.quotientInfEquivProdQuotient hPQ).symm
    let : Module.Finite R (M ⧸ (P ⊓ Q)) :=
      Module.Finite.equiv (Submodule.quotientInfEquivProdQuotient hPQ).symm
    infOfCoorient hPQ
        (Orientation.ofExact (Submodule.injective_subtype (P ⊓ Q))
          (LinearMap.exact_subtype_mkQ (P ⊓ Q)) (P ⊓ Q).mkQ_surjective oI
          (coorientInf hPQ νP νQ hc₁ hc₂) hk
          (finrank_quotient_inf_of_codisjoint hPQ hc₁ hc₂))
        νP νQ hk hc₁ hc₂ = oI := by
  intro _ _
  exact Orientation.kerOfExact_ofExact _ _ _ _ _ _ _

/-- **Characterization of the cooriented intersection orientation.**
`PaperLib.LinearAlgebra.Quotient.infOfCoorient` equals $o_I$ if and only if $o_I$ followed by
`PaperLib.LinearAlgebra.Quotient.coorientInf` induces $o_M$ along
$0 \to P \cap Q \to M \to M / (P \cap Q) \to 0$. -/
theorem infOfCoorient_eq_iff (oM : Orientation R M (Fin (k + (c₁ + c₂))))
    (oI : Orientation R ↥(P ⊓ Q) (Fin k))
    (νP : Orientation R (M ⧸ P) (Fin c₁)) (νQ : Orientation R (M ⧸ Q) (Fin c₂))
    (hk : finrank R ↥(P ⊓ Q) = k) (hc₁ : finrank R (M ⧸ P) = c₁)
    (hc₂ : finrank R (M ⧸ Q) = c₂) :
    let : Module.Free R (M ⧸ (P ⊓ Q)) :=
      Module.Free.of_equiv (Submodule.quotientInfEquivProdQuotient hPQ).symm
    let : Module.Finite R (M ⧸ (P ⊓ Q)) :=
      Module.Finite.equiv (Submodule.quotientInfEquivProdQuotient hPQ).symm
    infOfCoorient hPQ oM νP νQ hk hc₁ hc₂ = oI ↔
      Orientation.ofExact (Submodule.injective_subtype (P ⊓ Q))
        (LinearMap.exact_subtype_mkQ (P ⊓ Q)) (P ⊓ Q).mkQ_surjective oI
        (coorientInf hPQ νP νQ hc₁ hc₂) hk
        (finrank_quotient_inf_of_codisjoint hPQ hc₁ hc₂) = oM := by
  intro _ _
  exact Orientation.kerOfExact_eq_iff _ _ _ _ _ _ _ _

/-- Negating the ambient orientation $o_M$ negates
`PaperLib.LinearAlgebra.Quotient.infOfCoorient`. -/
@[simp, grind =]
theorem infOfCoorient_neg_ambient (oM : Orientation R M (Fin (k + (c₁ + c₂))))
    (νP : Orientation R (M ⧸ P) (Fin c₁)) (νQ : Orientation R (M ⧸ Q) (Fin c₂))
    (hk : finrank R ↥(P ⊓ Q) = k) (hc₁ : finrank R (M ⧸ P) = c₁)
    (hc₂ : finrank R (M ⧸ Q) = c₂) :
    infOfCoorient hPQ (-oM) νP νQ hk hc₁ hc₂ = -infOfCoorient hPQ oM νP νQ hk hc₁ hc₂ := by
  let : Module.Free R (M ⧸ (P ⊓ Q)) :=
    Module.Free.of_equiv (Submodule.quotientInfEquivProdQuotient hPQ).symm
  let : Module.Finite R (M ⧸ (P ⊓ Q)) :=
    Module.Finite.equiv (Submodule.quotientInfEquivProdQuotient hPQ).symm
  change Orientation.kerOfExact _ _ _ (-oM) _ _ _ = -Orientation.kerOfExact _ _ _ oM _ _ _
  exact Orientation.kerOfExact_neg_left _ _ _ _ _ _ _

/-- Negating the coorientation $\nu_P$ negates `PaperLib.LinearAlgebra.Quotient.infOfCoorient`. -/
@[simp, grind =]
theorem infOfCoorient_neg_left (oM : Orientation R M (Fin (k + (c₁ + c₂))))
    (νP : Orientation R (M ⧸ P) (Fin c₁)) (νQ : Orientation R (M ⧸ Q) (Fin c₂))
    (hk : finrank R ↥(P ⊓ Q) = k) (hc₁ : finrank R (M ⧸ P) = c₁)
    (hc₂ : finrank R (M ⧸ Q) = c₂) :
    infOfCoorient hPQ oM (-νP) νQ hk hc₁ hc₂ = -infOfCoorient hPQ oM νP νQ hk hc₁ hc₂ := by
  let : Module.Free R (M ⧸ (P ⊓ Q)) :=
    Module.Free.of_equiv (Submodule.quotientInfEquivProdQuotient hPQ).symm
  let : Module.Finite R (M ⧸ (P ⊓ Q)) :=
    Module.Finite.equiv (Submodule.quotientInfEquivProdQuotient hPQ).symm
  change Orientation.kerOfExact _ _ _ oM (coorientInf hPQ (-νP) νQ hc₁ hc₂) _ _ =
    -Orientation.kerOfExact _ _ _ oM (coorientInf hPQ νP νQ hc₁ hc₂) _ _
  rw [coorientInf_neg_left, Orientation.kerOfExact_neg_right]

/-- Negating the coorientation $\nu_Q$ negates `PaperLib.LinearAlgebra.Quotient.infOfCoorient`. -/
@[simp, grind =]
theorem infOfCoorient_neg_right (oM : Orientation R M (Fin (k + (c₁ + c₂))))
    (νP : Orientation R (M ⧸ P) (Fin c₁)) (νQ : Orientation R (M ⧸ Q) (Fin c₂))
    (hk : finrank R ↥(P ⊓ Q) = k) (hc₁ : finrank R (M ⧸ P) = c₁)
    (hc₂ : finrank R (M ⧸ Q) = c₂) :
    infOfCoorient hPQ oM νP (-νQ) hk hc₁ hc₂ = -infOfCoorient hPQ oM νP νQ hk hc₁ hc₂ := by
  let : Module.Free R (M ⧸ (P ⊓ Q)) :=
    Module.Free.of_equiv (Submodule.quotientInfEquivProdQuotient hPQ).symm
  let : Module.Finite R (M ⧸ (P ⊓ Q)) :=
    Module.Finite.equiv (Submodule.quotientInfEquivProdQuotient hPQ).symm
  change Orientation.kerOfExact _ _ _ oM (coorientInf hPQ νP (-νQ) hc₁ hc₂) _ _ =
    -Orientation.kerOfExact _ _ _ oM (coorientInf hPQ νP νQ hc₁ hc₂) _ _
  rw [coorientInf_neg_right, Orientation.kerOfExact_neg_right]

/-- Scaling the ambient orientation $o_M$ by a unit $u \in R^\times$ scales
`PaperLib.LinearAlgebra.Quotient.infOfCoorient` by $u$. -/
@[simp, grind =]
theorem infOfCoorient_units_smul_ambient (u : Rˣ) (oM : Orientation R M (Fin (k + (c₁ + c₂))))
    (νP : Orientation R (M ⧸ P) (Fin c₁)) (νQ : Orientation R (M ⧸ Q) (Fin c₂))
    (hk : finrank R ↥(P ⊓ Q) = k) (hc₁ : finrank R (M ⧸ P) = c₁)
    (hc₂ : finrank R (M ⧸ Q) = c₂) :
    infOfCoorient hPQ (u • oM) νP νQ hk hc₁ hc₂ = u • infOfCoorient hPQ oM νP νQ hk hc₁ hc₂ :=
  Module.Ray.units_smul_of_map_neg (F := fun o ↦ infOfCoorient hPQ o νP νQ hk hc₁ hc₂)
    (fun o ↦ infOfCoorient_neg_ambient hPQ o νP νQ hk hc₁ hc₂) u oM

/-- Scaling $\nu_P$ by a unit $u \in R^\times$ scales
`PaperLib.LinearAlgebra.Quotient.infOfCoorient` by $u$. -/
@[simp, grind =]
theorem infOfCoorient_units_smul_left (u : Rˣ) (oM : Orientation R M (Fin (k + (c₁ + c₂))))
    (νP : Orientation R (M ⧸ P) (Fin c₁)) (νQ : Orientation R (M ⧸ Q) (Fin c₂))
    (hk : finrank R ↥(P ⊓ Q) = k) (hc₁ : finrank R (M ⧸ P) = c₁)
    (hc₂ : finrank R (M ⧸ Q) = c₂) :
    infOfCoorient hPQ oM (u • νP) νQ hk hc₁ hc₂ = u • infOfCoorient hPQ oM νP νQ hk hc₁ hc₂ :=
  Module.Ray.units_smul_of_map_neg (F := fun o ↦ infOfCoorient hPQ oM o νQ hk hc₁ hc₂)
    (fun o ↦ infOfCoorient_neg_left hPQ oM o νQ hk hc₁ hc₂) u νP

/-- Scaling $\nu_Q$ by a unit $u \in R^\times$ scales
`PaperLib.LinearAlgebra.Quotient.infOfCoorient` by $u$. -/
@[simp, grind =]
theorem infOfCoorient_units_smul_right (u : Rˣ) (oM : Orientation R M (Fin (k + (c₁ + c₂))))
    (νP : Orientation R (M ⧸ P) (Fin c₁)) (νQ : Orientation R (M ⧸ Q) (Fin c₂))
    (hk : finrank R ↥(P ⊓ Q) = k) (hc₁ : finrank R (M ⧸ P) = c₁)
    (hc₂ : finrank R (M ⧸ Q) = c₂) :
    infOfCoorient hPQ oM νP (u • νQ) hk hc₁ hc₂ = u • infOfCoorient hPQ oM νP νQ hk hc₁ hc₂ :=
  Module.Ray.units_smul_of_map_neg (F := fun o ↦ infOfCoorient hPQ oM νP o hk hc₁ hc₂)
    (fun o ↦ infOfCoorient_neg_right hPQ oM νP o hk hc₁ hc₂) u νQ

/-- **Koszul swap law for ambient-dual intersection orientations.** Under the equality equivalence
`LinearEquiv.ofEq (P ⊓ Q) (Q ⊓ P) (inf_comm P Q)`, swapping the ordered pair of cooriented
transverse submodules $(P, \nu_P) \leftrightarrow (Q, \nu_Q)$ multiplies
`PaperLib.LinearAlgebra.Quotient.infOfCoorient` by $(-1)^{c_1 c_2}$. -/
theorem infOfCoorient_comm (oM : Orientation R M (Fin (k + (c₁ + c₂))))
    (νP : Orientation R (M ⧸ P) (Fin c₁)) (νQ : Orientation R (M ⧸ Q) (Fin c₂))
    (hk : finrank R ↥(P ⊓ Q) = k) (hc₁ : finrank R (M ⧸ P) = c₁)
    (hc₂ : finrank R (M ⧸ Q) = c₂) :
    let : Module.Free R ↥(Q ⊓ P) :=
      Module.Free.of_equiv (LinearEquiv.ofEq (P ⊓ Q) (Q ⊓ P) (inf_comm P Q))
    let : Module.Finite R ↥(Q ⊓ P) :=
      Module.Finite.equiv (LinearEquiv.ofEq (P ⊓ Q) (Q ⊓ P) (inf_comm P Q))
    Orientation.map (Fin k) (LinearEquiv.ofEq (P ⊓ Q) (Q ⊓ P) (inf_comm P Q))
        (infOfCoorient hPQ oM νP νQ hk hc₁ hc₂) =
      (-1 : Rˣ) ^ (c₁ * c₂) •
        infOfCoorient hPQ.symm
          (Orientation.reindex R M (finCongr (congrArg (k + ·) (add_comm c₁ c₂))) oM)
          νQ νP
          ((LinearEquiv.ofEq (P ⊓ Q) (Q ⊓ P) (inf_comm P Q)).finrank_eq.symm.trans hk)
          hc₂ hc₁ := by
  intro _ _
  let : Module.Free R (M ⧸ (P ⊓ Q)) :=
    Module.Free.of_equiv (Submodule.quotientInfEquivProdQuotient hPQ).symm
  let : Module.Finite R (M ⧸ (P ⊓ Q)) :=
    Module.Finite.equiv (Submodule.quotientInfEquivProdQuotient hPQ).symm
  let : Module.Free R (M ⧸ (Q ⊓ P)) :=
    Module.Free.of_equiv (Submodule.quotientInfEquivProdQuotient hPQ.symm).symm
  let : Module.Finite R (M ⧸ (Q ⊓ P)) :=
    Module.Finite.equiv (Submodule.quotientInfEquivProdQuotient hPQ.symm).symm
  change Orientation.map (Fin k) (LinearEquiv.ofEq (P ⊓ Q) (Q ⊓ P) (inf_comm P Q))
      (Orientation.kerOfExact _ _ _ oM (coorientInf hPQ νP νQ hc₁ hc₂) hk _) =
    (-1 : Rˣ) ^ (c₁ * c₂) •
      Orientation.kerOfExact _ _ _ _ (coorientInf hPQ.symm νQ νP hc₂ hc₁) _ _
  -- Step 1: Transport `kerOfExact` along `(κ', id_M, κ)` between the two short exact sequences.
  have hmap := Orientation.map_kerOfExact
    (Submodule.injective_subtype (P ⊓ Q)) (LinearMap.exact_subtype_mkQ (P ⊓ Q))
    (P ⊓ Q).mkQ_surjective
    (Submodule.injective_subtype (Q ⊓ P)) (LinearMap.exact_subtype_mkQ (Q ⊓ P))
    (Q ⊓ P).mkQ_surjective
    (LinearEquiv.ofEq (P ⊓ Q) (Q ⊓ P) (inf_comm P Q)) (LinearEquiv.refl R M)
    (Submodule.quotEquivOfEq (P ⊓ Q) (Q ⊓ P) (inf_comm P Q))
    (fun _ ↦ rfl) (fun _ ↦ rfl) oM (coorientInf hPQ νP νQ hc₁ hc₂) hk
    (finrank_quotient_inf_of_codisjoint hPQ hc₁ hc₂)
  -- Step 2: Apply `coorientInf_comm` and unit/reindex compatibility of `kerOfExact`.
  rw [hmap, Orientation.map_refl, Equiv.refl_apply, coorientInf_comm, kerOfExact_units_smul_right,
    kerOfExact_reindex_right (Submodule.injective_subtype (Q ⊓ P))
      (LinearMap.exact_subtype_mkQ (Q ⊓ P)) (Q ⊓ P).mkQ_surjective (add_comm c₁ c₂)]

/-- When $c_1 c_2$ is even, swapping $(P, \nu_P)$ and $(Q, \nu_Q)$ preserves
`PaperLib.LinearAlgebra.Quotient.infOfCoorient` up to `LinearEquiv.ofEq`. -/
theorem infOfCoorient_comm_of_even (oM : Orientation R M (Fin (k + (c₁ + c₂))))
    (νP : Orientation R (M ⧸ P) (Fin c₁)) (νQ : Orientation R (M ⧸ Q) (Fin c₂))
    (hk : finrank R ↥(P ⊓ Q) = k) (hc₁ : finrank R (M ⧸ P) = c₁)
    (hc₂ : finrank R (M ⧸ Q) = c₂) (heven : Even (c₁ * c₂)) :
    let : Module.Free R ↥(Q ⊓ P) :=
      Module.Free.of_equiv (LinearEquiv.ofEq (P ⊓ Q) (Q ⊓ P) (inf_comm P Q))
    let : Module.Finite R ↥(Q ⊓ P) :=
      Module.Finite.equiv (LinearEquiv.ofEq (P ⊓ Q) (Q ⊓ P) (inf_comm P Q))
    Orientation.map (Fin k) (LinearEquiv.ofEq (P ⊓ Q) (Q ⊓ P) (inf_comm P Q))
        (infOfCoorient hPQ oM νP νQ hk hc₁ hc₂) =
      infOfCoorient hPQ.symm
        (Orientation.reindex R M (finCongr (congrArg (k + ·) (add_comm c₁ c₂))) oM)
        νQ νP
        ((LinearEquiv.ofEq (P ⊓ Q) (Q ⊓ P) (inf_comm P Q)).finrank_eq.symm.trans hk)
        hc₂ hc₁ := by
  intro _ _
  rw [infOfCoorient_comm, heven.neg_one_pow, one_smul]

end Coorientation

/-! ### 3. Concrete Coorientation Witness on $\mathbb{Z} \times \mathbb{Z}$ -/

section IntCoorientWitness

/-- Canonical $\mathbb{Z}$-linear equivalence $(\mathbb{Z} \times \mathbb{Z}) / (\mathbb{Z} \times
\{0\}) \simeq_{\mathbb{Z}} \mathbb{Z}$ induced by the second projection. -/
noncomputable def intQuotFstEquiv : ((ℤ × ℤ) ⧸ Submodule.fst ℤ ℤ ℤ) ≃ₗ[ℤ] ℤ :=
  (LinearMap.snd ℤ ℤ ℤ).quotKerEquivOfSurjective Prod.snd_surjective

/-- Definitional formula for `PaperLib.LinearAlgebra.Quotient.intQuotFstEquiv`. -/
theorem intQuotFstEquiv_def :
    intQuotFstEquiv = (LinearMap.snd ℤ ℤ ℤ).quotKerEquivOfSurjective Prod.snd_surjective := by
  rfl

/-- Evaluating `PaperLib.LinearAlgebra.Quotient.intQuotFstEquiv` on the coset of `x : ℤ × ℤ`
extracts `x.2`. -/
@[simp, grind =]
theorem intQuotFstEquiv_mk (x : ℤ × ℤ) :
    intQuotFstEquiv (Submodule.Quotient.mk x) = x.2 := by
  rfl

/-- Canonical $\mathbb{Z}$-linear equivalence $(\mathbb{Z} \times \mathbb{Z}) / (\{0\} \times
\mathbb{Z}) \simeq_{\mathbb{Z}} \mathbb{Z}$ induced by the first projection. -/
noncomputable def intQuotSndEquiv : ((ℤ × ℤ) ⧸ Submodule.snd ℤ ℤ ℤ) ≃ₗ[ℤ] ℤ :=
  (LinearMap.fst ℤ ℤ ℤ).quotKerEquivOfSurjective Prod.fst_surjective

/-- Definitional formula for `PaperLib.LinearAlgebra.Quotient.intQuotSndEquiv`. -/
theorem intQuotSndEquiv_def :
    intQuotSndEquiv = (LinearMap.fst ℤ ℤ ℤ).quotKerEquivOfSurjective Prod.fst_surjective := by
  rfl

/-- Evaluating `PaperLib.LinearAlgebra.Quotient.intQuotSndEquiv` on the coset of `x : ℤ × ℤ`
extracts `x.1`. -/
@[simp, grind =]
theorem intQuotSndEquiv_mk (x : ℤ × ℤ) :
    intQuotSndEquiv (Submodule.Quotient.mk x) = x.1 := by
  rfl

/-- Concrete non-vacuity witness on $\mathbb{Z} \times \mathbb{Z}$: for the codimension-$1$
coordinate axes $P = \mathbb{Z} \times \{0\}$ and $Q = \{0\} \times \mathbb{Z}$ ($c_1 = c_2 = 1$,
$k = 0$), swapping $(P, \nu_P)$ and $(Q, \nu_Q)$ multiplies the rank-zero intersection
orientation `PaperLib.LinearAlgebra.Quotient.infOfCoorient` by $(-1)^{1 \cdot 1} = -1$, strictly
reversing it. -/
theorem map_infOfCoorient_fst_snd_int :
    let hPQ := (Submodule.isCompl_fst_snd ℤ ℤ ℤ).codisjoint
    let : Module.Free ℤ ((ℤ × ℤ) ⧸ Submodule.fst ℤ ℤ ℤ) :=
      Module.Free.of_equiv intQuotFstEquiv.symm
    let : Module.Finite ℤ ((ℤ × ℤ) ⧸ Submodule.fst ℤ ℤ ℤ) :=
      Module.Finite.equiv intQuotFstEquiv.symm
    let : Module.Free ℤ ((ℤ × ℤ) ⧸ Submodule.snd ℤ ℤ ℤ) :=
      Module.Free.of_equiv intQuotSndEquiv.symm
    let : Module.Finite ℤ ((ℤ × ℤ) ⧸ Submodule.snd ℤ ℤ ℤ) :=
      Module.Finite.equiv intQuotSndEquiv.symm
    let : Subsingleton ↥(Submodule.fst ℤ ℤ ℤ ⊓ Submodule.snd ℤ ℤ ℤ) := by
      rw [Submodule.fst_inf_snd]
      infer_instance
    let : Subsingleton ↥(Submodule.snd ℤ ℤ ℤ ⊓ Submodule.fst ℤ ℤ ℤ) := by
      rw [inf_comm, Submodule.fst_inf_snd]
      infer_instance
    have hc₁ : finrank ℤ ((ℤ × ℤ) ⧸ Submodule.fst ℤ ℤ ℤ) = 1 :=
      intQuotFstEquiv.finrank_eq.trans (Module.finrank_self ℤ)
    have hc₂ : finrank ℤ ((ℤ × ℤ) ⧸ Submodule.snd ℤ ℤ ℤ) = 1 :=
      intQuotSndEquiv.finrank_eq.trans (Module.finrank_self ℤ)
    have hk₁ : finrank ℤ ↥(Submodule.fst ℤ ℤ ℤ ⊓ Submodule.snd ℤ ℤ ℤ) = 0 :=
      Module.finrank_zero_of_subsingleton
    have hk₂ : finrank ℤ ↥(Submodule.snd ℤ ℤ ℤ ⊓ Submodule.fst ℤ ℤ ℤ) = 0 :=
      Module.finrank_zero_of_subsingleton
    let νP :=
      Orientation.map (Fin 1) intQuotFstEquiv.symm (Basis.singleton (Fin 1) ℤ).orientation
    let νQ :=
      Orientation.map (Fin 1) intQuotSndEquiv.symm (Basis.singleton (Fin 1) ℤ).orientation
    let oM : Orientation ℤ (ℤ × ℤ) (Fin (0 + (1 + 1))) := (Basis.finTwoProd ℤ).orientation
    Orientation.map (Fin 0)
        (LinearEquiv.ofEq (Submodule.fst ℤ ℤ ℤ ⊓ Submodule.snd ℤ ℤ ℤ)
          (Submodule.snd ℤ ℤ ℤ ⊓ Submodule.fst ℤ ℤ ℤ)
          (inf_comm (Submodule.fst ℤ ℤ ℤ) (Submodule.snd ℤ ℤ ℤ)))
        (infOfCoorient hPQ oM νP νQ hk₁ hc₁ hc₂) =
      -infOfCoorient hPQ.symm oM νQ νP hk₂ hc₂ hc₁ := by
  intro hPQ _ _ _ _ _ _ hc₁ hc₂ hk₁ hk₂ νP νQ oM
  rw [infOfCoorient_comm]
  simp [Module.Ray.neg_units_smul]

end IntCoorientWitness

end PaperLib.LinearAlgebra.Quotient
