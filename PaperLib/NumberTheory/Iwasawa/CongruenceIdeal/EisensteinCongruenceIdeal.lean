/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Tactic.Ring

/-!
# Klingen Boundary Elimination and the Cuspidal Eisenstein Congruence Ideal

Let $\Lambda$ be a commutative ring and $M$ a $\Lambda$-module of $\Lambda$-adic $q$-expansions or
automorphic forms equipped with a $\Lambda$-linear Klingen boundary constant-term map
$\mathrm{ct} : M \to_{\Lambda} B$ whose kernel $S := \ker(\mathrm{ct})$ is the cuspidal submodule.
Given a commuting family of $\Lambda$-linear Hecke operators $T_i : M \to_{\Lambda} M$ preserving
$S$ and an Eisenstein eigenform $E \in M$ ($T_i E = \lambda_{\mathrm{Eis}}(i) E$) whose boundary
constant term factors as $\mathrm{ct}(E) = L_{\mathrm{val}} \cdot b_0$ for a $p$-adic $L$-series
element $L_{\mathrm{val}} \in \Lambda$ and a normalized boundary class $b_0 \in B$, this module
develops the algebraic boundary-elimination and congruence-ideal divisibility theory of
C. Skinner and E. Urban (*Invent. Math.* 195 (2014), 1--277, Sections 11--12) and X. Wan
(*Forum Math. Sigma* 3 (2015), e18, Sections 6--7).

1. **Klingen constant-term exact sequence and Hecke descent**: cuspidal submodule
   $S = \ker(\mathrm{ct})$, idempotent projection along any $\Lambda$-linear section
   $\sigma : B \to_{\Lambda} M$, direct-sum splitting $M = S \oplus \sigma(B)$, restricted
   cuspidal Hecke operators $T_i|_S \in \mathrm{End}_{\Lambda}(S)$, and quotient operators on
   $M / S$.
2. **Boundary-lift subtraction and boundary-annihilating Hecke projections**: for any boundary
   lift $E_{\mathrm{lift}} \in M$ with $\mathrm{ct}(E_{\mathrm{lift}}) = b_0$, the cuspidalized
   form $F_{\mathrm{cusp}} := E - L_{\mathrm{val}} \cdot E_{\mathrm{lift}}$ lies in $S$, satisfies
   $T_i F_{\mathrm{cusp}} - \lambda_{\mathrm{Eis}}(i) F_{\mathrm{cusp}} \in L_{\mathrm{val}} S$,
   and has $\beta$-th Fourier coefficient
   $c_\beta(E) - L_{\mathrm{val}} c_\beta(E_{\mathrm{lift}})$. Dual projection via a commuting
   operator $H_{\mathrm{ann}}$ with $\mathrm{ct} \circ H_{\mathrm{ann}} = 0$ produces an
   eigencongruent cusp form with coefficient $\delta_{\mathrm{Eis}} c_\beta(E)$ modulo
   $(L_{\mathrm{val}})$.
3. **Cuspidal Eisenstein congruence ideal and colon-ideal divisibility**: on the generated cuspidal
   Hecke algebra $\mathbb{T}_{\mathrm{cusp}} \subseteq \mathrm{End}_{\Lambda}(S)$, the congruence
   ideal $\eta_{\mathrm{Eis}} = \mathbb{T}_{\mathrm{cusp}} \cap I_{\mathrm{Eis}} \subseteq \Lambda$
   and the annihilator of $S / (I_{\mathrm{Eis}} S + L_{\mathrm{val}} S)$ lie in
   $(L_{\mathrm{val}} : c_\beta(E))$, reducing to $(L_{\mathrm{val}})$ when $c_\beta(E) \in
   \Lambda^\times$ and forcing $F_{\mathrm{cusp}} \not\equiv 0 \pmod{P}$ whenever $L_{\mathrm{val}}
   \in P$ and $c_\beta(E) \notin P$.
4. **Concrete $q$-expansion realizations**: explicit unconditional realizations on formal power
   series $\mathbb{Z}[X]\llbracket q \rrbracket$ and $\mathbb{Z}_p\llbracket q \rrbracket$.

## Main declarations

* `Congruence.cuspidalSubmodule`,
  `Congruence.cuspidalProjOfSection`,
  `Congruence.cuspidalHeckeOp`,
  `Congruence.quotientBoundaryHeckeOp`
* `Congruence.coeffPair_zero_apply`,
  `Congruence.cuspidalizedForm`,
  `Congruence.mkCuspidalizedForm`,
  `Congruence.cuspidalHecke_mkCuspidalizedForm_sub_mem`,
  `Congruence.annihilatorProjectedForm`
* `Congruence.cuspidalHeckeAlgebra`,
  `Congruence.eisensteinIdeal`,
  `Congruence.eisensteinCongruenceIdeal`,
  `Congruence.eisensteinCongruenceIdeal_le_colon`,
  `Congruence.annihilator_eisensteinCongruenceQuotient_le_colon`
* `Congruence.polyIntQExp_congruenceIdeal_eq_span_X`,
  `Congruence.padicIntQExp_congruenceIdeal_eq_span_pow`

## References

* C. Skinner and E. Urban, *The Iwasawa Main Conjectures for $\mathrm{GL}_2$*,
  Invent. Math. **195** (2014), no. 1, 1–277.
* H. Hida, *Elementary Theory of $L$-functions and Eisenstein Series*, London Mathematical
  Society Student Texts **26**, Cambridge University Press (1993).
-/

public noncomputable section

open scoped Pointwise Polynomial PowerSeries

namespace PaperLib.NumberTheory.Iwasawa.CongruenceIdeal.Congruence

/-! ### 1. Klingen Constant-Term Exact Sequence, Splitting Projectors, and Hecke Descent -/

section KlingenExactSequence

variable {Λ : Type*} [CommRing Λ]
variable {M B : Type*} [AddCommGroup M] [Module Λ M] [AddCommGroup B] [Module Λ B]

/-- The cuspidal $\Lambda$-submodule $S := \ker(\mathrm{ct}) \subseteq M$ of forms with vanishing
Klingen boundary constant term. -/
@[expose]
def cuspidalSubmodule (ct : M →ₗ[Λ] B) : Submodule Λ M := LinearMap.ker ct

/-- Definitional unfolding of `cuspidalSubmodule`. -/
theorem cuspidalSubmodule_def (ct : M →ₗ[Λ] B) : cuspidalSubmodule ct = LinearMap.ker ct := rfl

/-- Membership in `cuspidalSubmodule ct` holds if and only if $\mathrm{ct}(m) = 0$. -/
theorem mem_cuspidalSubmodule_iff (ct : M →ₗ[Λ] B) (m : M) :
    m ∈ cuspidalSubmodule ct ↔ ct m = 0 := LinearMap.mem_ker

/-- Cuspidal projection endomorphism $\mathrm{id}_M - \sigma \circ \mathrm{ct}$ along a boundary
lift $\sigma : B \to_{\Lambda} M$. -/
@[expose]
def cuspidalProjOfSection (ct : M →ₗ[Λ] B) (σ : B →ₗ[Λ] M) : M →ₗ[Λ] M :=
  LinearMap.id - σ.comp ct

/-- Pointwise evaluation of `cuspidalProjOfSection`. -/
theorem cuspidalProjOfSection_apply (ct : M →ₗ[Λ] B) (σ : B →ₗ[Λ] M) (m : M) :
    cuspidalProjOfSection ct σ m = m - σ (ct m) := rfl

/-- When $\mathrm{ct} \circ \sigma = \mathrm{id}_B$, `cuspidalProjOfSection ct σ` maps $M$ into
`cuspidalSubmodule ct`. -/
theorem cuspidalProjOfSection_mem_cuspidalSubmodule {ct : M →ₗ[Λ] B} {σ : B →ₗ[Λ] M}
    (hsec : ct.comp σ = LinearMap.id) (m : M) :
    cuspidalProjOfSection ct σ m ∈ cuspidalSubmodule ct := by
  rw [mem_cuspidalSubmodule_iff, cuspidalProjOfSection_apply, map_sub]
  have h1 : ct (σ (ct m)) = (ct.comp σ) (ct m) := rfl
  rw [h1, hsec, LinearMap.id_apply, sub_self]

/-- Every cuspidal form $m \in \ker(\mathrm{ct})$ is fixed by `cuspidalProjOfSection ct σ`. -/
theorem cuspidalProjOfSection_eq_self_of_mem {ct : M →ₗ[Λ] B} (σ : B →ₗ[Λ] M) {m : M}
    (hm : m ∈ cuspidalSubmodule ct) : cuspidalProjOfSection ct σ m = m := by
  have hct : ct m = 0 := hm
  rw [cuspidalProjOfSection_apply, hct, map_zero, sub_zero]

/-- When $\mathrm{ct} \circ \sigma = \mathrm{id}_B$, `cuspidalProjOfSection ct σ` is idempotent. -/
theorem cuspidalProjOfSection_idem {ct : M →ₗ[Λ] B} {σ : B →ₗ[Λ] M}
    (hsec : ct.comp σ = LinearMap.id) :
    (cuspidalProjOfSection ct σ).comp (cuspidalProjOfSection ct σ) =
      cuspidalProjOfSection ct σ := by
  ext m
  exact cuspidalProjOfSection_eq_self_of_mem σ
    (cuspidalProjOfSection_mem_cuspidalSubmodule hsec m)

/-- Direct-sum decomposition $M = \ker(\mathrm{ct}) \oplus \mathrm{im}(\sigma)$ along a section. -/
theorem cuspidalSubmodule_directSum_of_section {ct : M →ₗ[Λ] B} {σ : B →ₗ[Λ] M}
    (hsec : ct.comp σ = LinearMap.id) :
    cuspidalSubmodule ct ⊔ LinearMap.range σ = ⊤ ∧
      Disjoint (cuspidalSubmodule ct) (LinearMap.range σ) := by
  constructor
  · rw [eq_top_iff]
    intro m _
    have hsplit : m = cuspidalProjOfSection ct σ m + σ (ct m) := by
      rw [cuspidalProjOfSection_apply, sub_add_cancel]
    rw [hsplit]
    exact Submodule.add_mem_sup (cuspidalProjOfSection_mem_cuspidalSubmodule hsec m) ⟨ct m, rfl⟩
  · rw [Submodule.disjoint_def]
    intro m hm_ker hm_range
    rcases hm_range with ⟨b, rfl⟩
    have hb : b = 0 := by
      have h1 : (ct.comp σ) b = ct (σ b) := rfl
      rw [hsec, LinearMap.id_apply] at h1
      rw [h1]
      exact hm_ker
    rw [hb, map_zero]

/-- Predicate that a family of $\Lambda$-linear Hecke operators preserves `cuspidalSubmodule ct`. -/
@[expose]
def IsCuspidalPreserving (ct : M →ₗ[Λ] B) {ι : Type*} (T_op : ι → (M →ₗ[Λ] M)) : Prop :=
  ∀ i : ι, ∀ x : M, x ∈ cuspidalSubmodule ct → T_op i x ∈ cuspidalSubmodule ct

/-- Predicate that a family of $\Lambda$-linear endomorphisms commutes pairwise. -/
@[expose]
def IsCommutingFamily {N : Type*} [AddCommGroup N] [Module Λ N]
    {ι : Type*} (T_op : ι → (N →ₗ[Λ] N)) : Prop :=
  ∀ i j : ι, (T_op i).comp (T_op j) = (T_op j).comp (T_op i)

/-- Predicate that $E \in M$ is a Hecke eigenform for $T_{\mathrm{op}}$ with eigenvalues `eig`. -/
@[expose]
def IsHeckeEigenform {ι : Type*} (T_op : ι → (M →ₗ[Λ] M)) (eig : ι → Λ) (E : M) : Prop :=
  ∀ i : ι, T_op i E = eig i • E

/-- Restriction of the $i$-th Hecke operator $T_i : M \to_{\Lambda} M$ to `cuspidalSubmodule ct`. -/
@[expose]
def cuspidalHeckeOp (ct : M →ₗ[Λ] B) {ι : Type*} (T_op : ι → (M →ₗ[Λ] M))
    (hpres : IsCuspidalPreserving ct T_op) (i : ι) : Module.End Λ (cuspidalSubmodule ct) :=
  LinearMap.restrict (T_op i) (hpres i)

/-- Coercion formula for `cuspidalHeckeOp`. -/
theorem coe_cuspidalHeckeOp_apply (ct : M →ₗ[Λ] B) {ι : Type*} (T_op : ι → (M →ₗ[Λ] M))
    (hpres : IsCuspidalPreserving ct T_op) (i : ι) (s : cuspidalSubmodule ct) :
    ((cuspidalHeckeOp ct T_op hpres i s : cuspidalSubmodule ct) : M) = T_op i s := rfl

/-- Restricting a pairwise commuting Hecke family to `cuspidalSubmodule ct` preserves pairwise
commutativity. -/
theorem cuspidalHeckeOp_isCommutingFamily (ct : M →ₗ[Λ] B) {ι : Type*}
    (T_op : ι → (M →ₗ[Λ] M)) (hpres : IsCuspidalPreserving ct T_op)
    (hcomm : IsCommutingFamily T_op) : IsCommutingFamily (cuspidalHeckeOp ct T_op hpres) := by
  intro i j
  ext s
  exact LinearMap.congr_fun (hcomm i j) (s : M)

/-- Quotient Hecke operator descended from $T_i : M \to_{\Lambda} M$ to $M / \ker(\mathrm{ct})$. -/
@[expose]
def quotientBoundaryHeckeOp (ct : M →ₗ[Λ] B) {ι : Type*} (T_op : ι → (M →ₗ[Λ] M))
    (hpres : IsCuspidalPreserving ct T_op) (i : ι) : Module.End Λ (M ⧸ cuspidalSubmodule ct) :=
  Submodule.mapQ (cuspidalSubmodule ct) (cuspidalSubmodule ct) (T_op i) (hpres i)

/-- Action of `quotientBoundaryHeckeOp` on $[m] \in M / \ker(\mathrm{ct})$. -/
theorem quotientBoundaryHeckeOp_mk (ct : M →ₗ[Λ] B) {ι : Type*} (T_op : ι → (M →ₗ[Λ] M))
    (hpres : IsCuspidalPreserving ct T_op) (i : ι) (m : M) :
    quotientBoundaryHeckeOp ct T_op hpres i (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (T_op i m) := rfl

/-- An Eisenstein eigenform $E \in M$ projects to a Hecke eigenclass in $M / \ker(\mathrm{ct})$. -/
theorem quotientBoundaryHeckeOp_eigenform {ct : M →ₗ[Λ] B} {ι : Type*}
    {T_op : ι → (M →ₗ[Λ] M)} (hpres : IsCuspidalPreserving ct T_op)
    {eig : ι → Λ} {E : M} (hE : IsHeckeEigenform T_op eig E) (i : ι) :
    quotientBoundaryHeckeOp ct T_op hpres i (Submodule.Quotient.mk E) =
      eig i • Submodule.Quotient.mk E := by
  rw [quotientBoundaryHeckeOp_mk, hE i, Submodule.Quotient.mk_smul]

end KlingenExactSequence

/-! ### 2. Faithful Fourier Pairings and the Two Cuspidalization Constructions -/

section CuspidalizationConstructions

variable {Λ : Type*} [CommRing Λ]
variable {M B Idx : Type*} [AddCommGroup M] [Module Λ M] [AddCommGroup B] [Module Λ B]

/-- Every $\Lambda$-linear Fourier coefficient pairing vanishes identically at $0 \in M$. -/
theorem coeffPair_zero_apply (coeffPair : M →ₗ[Λ] (Idx → Λ)) (β : Idx) :
    coeffPair 0 β = 0 := by rw [map_zero, Pi.zero_apply]

/-- Evaluation of the $\beta$-th Fourier coefficient as a $\Lambda$-linear functional. -/
@[simps -isSimp, expose]
def coeffEval (coeffPair : M →ₗ[Λ] (Idx → Λ)) (β : Idx) : M →ₗ[Λ] Λ where
  toFun m := coeffPair m β
  map_add' x y := by rw [map_add, Pi.add_apply]
  map_smul' r x := by rw [map_smul, Pi.smul_apply, RingHom.id_apply]

/-- Restriction of the $\beta$-th Fourier coefficient functional to `cuspidalSubmodule ct`. -/
@[expose]
def cuspidalCoeffEval (ct : M →ₗ[Λ] B) (coeffPair : M →ₗ[Λ] (Idx → Λ)) (β : Idx) :
    cuspidalSubmodule ct →ₗ[Λ] Λ := (coeffEval coeffPair β).comp (cuspidalSubmodule ct).subtype

/-- Pointwise evaluation of `cuspidalCoeffEval`. -/
theorem cuspidalCoeffEval_apply (ct : M →ₗ[Λ] B) (coeffPair : M →ₗ[Λ] (Idx → Λ))
    (β : Idx) (s : cuspidalSubmodule ct) :
    cuspidalCoeffEval ct coeffPair β s = coeffPair (s : M) β := rfl

attribute [scoped simp] cuspidalProjOfSection_apply cuspidalCoeffEval_apply

/-- Predicate that a Fourier coefficient map separates all forms ($q$-expansion principle). -/
@[expose]
def IsFaithfulExpansion (coeffPair : M →ₗ[Λ] (Idx → Λ)) : Prop :=
  ∀ m : M, (∀ β : Idx, coeffPair m β = 0) → m = 0

/-- `IsFaithfulExpansion coeffPair` is equivalent to injectivity of `coeffPair`. -/
theorem isFaithfulExpansion_iff_injective (coeffPair : M →ₗ[Λ] (Idx → Λ)) :
    IsFaithfulExpansion coeffPair ↔ Function.Injective coeffPair := by
  constructor
  · intro hfaith m₁ m₂ heq
    rw [← sub_eq_zero]
    exact hfaith _ fun β ↦ by rw [map_sub, Pi.sub_apply, sub_eq_zero, congr_fun heq β]
  · intro hinj m hm
    exact hinj (funext fun β ↦ by rw [hm β, coeffPair_zero_apply])

/-- Predicate that $m \in M$ has vanishing Fourier coefficients on `CuspidalIdx`. -/
@[expose]
def VanishesOnIndices (coeffPair : M →ₗ[Λ] (Idx → Λ)) (CuspidalIdx : Set Idx) (m : M) : Prop :=
  ∀ β ∈ CuspidalIdx, coeffPair m β = 0

/-- Klingen--Siegel boundary-lift subtraction $F_{\mathrm{cusp}} := E - L_{\mathrm{val}} \cdot
E_{\mathrm{lift}}$. -/
@[expose]
def cuspidalizedForm (L_val : Λ) (E E_lift : M) : M := E - L_val • E_lift

/-- Definitional unfolding of `cuspidalizedForm`. -/
theorem cuspidalizedForm_def (L_val : Λ) (E E_lift : M) :
    cuspidalizedForm L_val E E_lift = E - L_val • E_lift := rfl

/-- If $\mathrm{ct}(E) = L_{\mathrm{val}} \cdot b_0$ and $\mathrm{ct}(E_{\mathrm{lift}}) = b_0$,
then `cuspidalizedForm L_val E E_lift` lies in `cuspidalSubmodule ct`. -/
theorem cuspidalizedForm_mem_cuspidalSubmodule {ct : M →ₗ[Λ] B} {L_val : Λ} {E E_lift : M}
    {b₀ : B} (hE_ct : ct E = L_val • b₀) (hlift_ct : ct E_lift = b₀) :
    cuspidalizedForm L_val E E_lift ∈ cuspidalSubmodule ct := by
  rw [mem_cuspidalSubmodule_iff, cuspidalizedForm_def, map_sub, map_smul, hE_ct, hlift_ct,
    sub_self]

/-- Bundled element of `cuspidalSubmodule ct` for $E - L_{\mathrm{val}} E_{\mathrm{lift}}$. -/
@[expose]
def mkCuspidalizedForm (ct : M →ₗ[Λ] B) (L_val : Λ) (E E_lift : M) (b₀ : B)
    (hE_ct : ct E = L_val • b₀) (hlift_ct : ct E_lift = b₀) : cuspidalSubmodule ct :=
  ⟨cuspidalizedForm L_val E E_lift, cuspidalizedForm_mem_cuspidalSubmodule hE_ct hlift_ct⟩

/-- Underlying element of `mkCuspidalizedForm` in $M$. -/
theorem coe_mkCuspidalizedForm (ct : M →ₗ[Λ] B) (L_val : Λ) (E E_lift : M) (b₀ : B)
    (hE_ct : ct E = L_val • b₀) (hlift_ct : ct E_lift = b₀) :
    (mkCuspidalizedForm ct L_val E E_lift b₀ hE_ct hlift_ct : M) =
      cuspidalizedForm L_val E E_lift := rfl

/-- Hecke defect formula $T_i F_{\mathrm{cusp}} - \lambda(i) F_{\mathrm{cusp}} =
L_{\mathrm{val}} (\lambda(i) E_{\mathrm{lift}} - T_i E_{\mathrm{lift}})$. -/
theorem hecke_cuspidalizedForm_sub_smul {ι : Type*} {T_op : ι → (M →ₗ[Λ] M)} {eig : ι → Λ}
    {E : M} (hE_eig : IsHeckeEigenform T_op eig E) (L_val : Λ) (E_lift : M) (i : ι) :
    T_op i (cuspidalizedForm L_val E E_lift) - eig i • cuspidalizedForm L_val E E_lift =
      L_val • (eig i • E_lift - T_op i E_lift) := by
  rw [cuspidalizedForm_def, map_sub, map_smul, hE_eig i, smul_sub, smul_sub,
    smul_comm (eig i) L_val E_lift]
  abel

/-- Over a torsion-free boundary module $B$ (`[NoZeroSMulDivisors Λ B]`) with $L_{\mathrm{val}}
\neq 0$, preservation of `cuspidalSubmodule ct` and $T_i E = \lambda(i) E$ automatically force
$\mathrm{ct}(T_i E_{\mathrm{lift}}) = \lambda(i) \cdot b_0$. -/
theorem ct_hecke_lift_eq_smul_of_noZeroSMulDivisors [NoZeroSMulDivisors Λ B]
    {ct : M →ₗ[Λ] B} {ι : Type*} {T_op : ι → (M →ₗ[Λ] M)}
    (hpres : IsCuspidalPreserving ct T_op) {eig : ι → Λ} {E E_lift : M} {b₀ : B}
    {L_val : Λ} (hL : L_val ≠ 0) (hE_eig : IsHeckeEigenform T_op eig E)
    (hE_ct : ct E = L_val • b₀) (hlift_ct : ct E_lift = b₀) (i : ι) :
    ct (T_op i E_lift) = eig i • b₀ := by
  have hmem := hpres i _ (cuspidalizedForm_mem_cuspidalSubmodule hE_ct hlift_ct)
  rw [mem_cuspidalSubmodule_iff, cuspidalizedForm_def, map_sub, map_smul, map_sub, map_smul,
    hE_eig i, map_smul, hE_ct, smul_comm (eig i) L_val b₀, ← smul_sub] at hmem
  rcases eq_zero_or_eq_zero_of_smul_eq_zero hmem with hzero | hsub
  · exact absurd hzero hL
  · exact (sub_eq_zero.mp hsub).symm

/-- When $\mathrm{ct}(E_{\mathrm{lift}}) = b_0$ and $\mathrm{ct}(T_i E_{\mathrm{lift}}) =
\lambda(i) \cdot b_0$, the defect $\lambda(i) E_{\mathrm{lift}} - T_i E_{\mathrm{lift}}$ lies in
`cuspidalSubmodule ct`. -/
theorem hecke_defect_mem_cuspidalSubmodule {ct : M →ₗ[Λ] B} {ι : Type*}
    {T_op : ι → (M →ₗ[Λ] M)} {eig : ι → Λ} {E_lift : M} {b₀ : B}
    (hlift_ct : ct E_lift = b₀) (hbdry_eig : ∀ i : ι, ct (T_op i E_lift) = eig i • b₀) (i : ι) :
    eig i • E_lift - T_op i E_lift ∈ cuspidalSubmodule ct := by
  rw [mem_cuspidalSubmodule_iff, map_sub, map_smul, hlift_ct, hbdry_eig i, sub_self]

/-- Inside $S = \ker(\mathrm{ct})$, `mkCuspidalizedForm` satisfies the cuspidal Hecke
eigencongruence $T_i|_S F_{\mathrm{cusp}} - \lambda(i) F_{\mathrm{cusp}} \in L_{\mathrm{val}} S$. -/
theorem cuspidalHecke_mkCuspidalizedForm_sub_mem {ct : M →ₗ[Λ] B} {ι : Type*}
    {T_op : ι → (M →ₗ[Λ] M)} (hpres : IsCuspidalPreserving ct T_op)
    {eig : ι → Λ} {L_val : Λ} {E E_lift : M} {b₀ : B}
    (hE_eig : IsHeckeEigenform T_op eig E) (hE_ct : ct E = L_val • b₀)
    (hlift_ct : ct E_lift = b₀) (hbdry_eig : ∀ i : ι, ct (T_op i E_lift) = eig i • b₀) (i : ι) :
    cuspidalHeckeOp ct T_op hpres i
        (mkCuspidalizedForm ct L_val E E_lift b₀ hE_ct hlift_ct) -
      eig i • mkCuspidalizedForm ct L_val E E_lift b₀ hE_ct hlift_ct ∈
      (Ideal.span {L_val}) • (⊤ : Submodule Λ (cuspidalSubmodule ct)) := by
  let defect : cuspidalSubmodule ct :=
    ⟨eig i • E_lift - T_op i E_lift, hecke_defect_mem_cuspidalSubmodule hlift_ct hbdry_eig i⟩
  have heq :
      cuspidalHeckeOp ct T_op hpres i (mkCuspidalizedForm ct L_val E E_lift b₀ hE_ct hlift_ct) -
        eig i • mkCuspidalizedForm ct L_val E E_lift b₀ hE_ct hlift_ct = L_val • defect := by
    ext
    exact hecke_cuspidalizedForm_sub_smul hE_eig L_val E_lift i
  rw [heq]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self L_val) Submodule.mem_top

/-- Fourier coefficient formula $c_\beta(E - L_{\mathrm{val}} E_{\mathrm{lift}}) =
c_\beta(E) - L_{\mathrm{val}} c_\beta(E_{\mathrm{lift}})$. -/
theorem coeffPair_cuspidalizedForm (coeffPair : M →ₗ[Λ] (Idx → Λ))
    (L_val : Λ) (E E_lift : M) (β : Idx) :
    coeffPair (cuspidalizedForm L_val E E_lift) β =
      coeffPair E β - L_val * coeffPair E_lift β := by
  rw [cuspidalizedForm_def, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- Exact preservation of interior Fourier coefficients when $E_{\mathrm{lift}}$ vanishes on
`CuspidalIdx`. -/
theorem coeffPair_cuspidalizedForm_eq_of_vanishesOnIndices {coeffPair : M →ₗ[Λ] (Idx → Λ)}
    {CuspidalIdx : Set Idx} {E_lift : M} (hvan : VanishesOnIndices coeffPair CuspidalIdx E_lift)
    (L_val : Λ) (E : M) {β : Idx} (hβ : β ∈ CuspidalIdx) :
    coeffPair (cuspidalizedForm L_val E E_lift) β = coeffPair E β := by
  rw [coeffPair_cuspidalizedForm, hvan β hβ, mul_zero, sub_zero]

/-- Second canonical cuspidalization construction: given $H_{\mathrm{ann}} : M \to_{\Lambda} M$
annihilating the boundary ($\mathrm{ct} \circ H_{\mathrm{ann}} = 0$), define
$H_{\mathrm{ann}}(E) \in \ker(\mathrm{ct})$. -/
@[expose]
def annihilatorProjectedForm (ct : M →ₗ[Λ] B) (H_ann : M →ₗ[Λ] M)
    (hann_ker : ct.comp H_ann = 0) (E : M) : cuspidalSubmodule ct :=
  ⟨H_ann E, LinearMap.congr_fun hann_ker E⟩

/-- If $\mathrm{ct} \circ H_{\mathrm{ann}} = 0$, $H_{\mathrm{ann}}$ commutes with $T_{\mathrm{op}}$,
and $E$ is an Eisenstein pseudo-eigenform modulo $L_{\mathrm{val}} M$ on which $H_{\mathrm{ann}}$
acts as $\delta_{\mathrm{Eis}}$ modulo $L_{\mathrm{val}} M$, then `annihilatorProjectedForm` is
eigencongruent modulo $L_{\mathrm{val}} S$ with $\beta$-th Fourier coefficient congruent to
$\delta_{\mathrm{Eis}} c_\beta(E)$ modulo $(L_{\mathrm{val}})$. -/
theorem annihilatorProjectedForm_congruence {ct : M →ₗ[Λ] B} {ι : Type*}
    {T_op : ι → (M →ₗ[Λ] M)} (hpres : IsCuspidalPreserving ct T_op)
    (coeffPair : M →ₗ[Λ] (Idx → Λ)) {H_ann : M →ₗ[Λ] M} (hann_ker : ct.comp H_ann = 0)
    (hcomm : ∀ i : ι, (T_op i).comp H_ann = H_ann.comp (T_op i))
    {eig : ι → Λ} {L_val δ_Eis : Λ} {E : M}
    (hE_mod : ∀ i : ι, ∃ r : M, T_op i E - eig i • E = L_val • r)
    (hE_ann : ∃ r₀ : M, H_ann E - δ_Eis • E = L_val • r₀) (β : Idx) :
    (∀ i : ι,
      cuspidalHeckeOp ct T_op hpres i (annihilatorProjectedForm ct H_ann hann_ker E) -
        eig i • annihilatorProjectedForm ct H_ann hann_ker E ∈
        (Ideal.span {L_val}) • (⊤ : Submodule Λ (cuspidalSubmodule ct))) ∧
      coeffPair (annihilatorProjectedForm ct H_ann hann_ker E : M) β -
        δ_Eis * coeffPair E β ∈ Ideal.span {L_val} := by
  constructor
  · intro i
    rcases hE_mod i with ⟨r, hr⟩
    have heq :
        cuspidalHeckeOp ct T_op hpres i (annihilatorProjectedForm ct H_ann hann_ker E) -
          eig i • annihilatorProjectedForm ct H_ann hann_ker E =
        L_val • annihilatorProjectedForm ct H_ann hann_ker r := by
      ext
      change T_op i (H_ann E) - eig i • H_ann E = L_val • H_ann r
      have hc : T_op i (H_ann E) = H_ann (T_op i E) := LinearMap.congr_fun (hcomm i) E
      rw [hc, ← map_smul H_ann (eig i) E, ← map_sub, hr, map_smul]
    rw [heq]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self L_val) Submodule.mem_top
  · rcases hE_ann with ⟨r₀, hr₀⟩
    change coeffPair (H_ann E) β - δ_Eis * coeffPair E β ∈ Ideal.span {L_val}
    have hc : coeffPair (H_ann E - δ_Eis • E) β = coeffPair (L_val • r₀) β := by rw [hr₀]
    rw [map_sub, map_smul, map_smul, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul] at hc
    exact Ideal.mem_span_singleton.mpr ⟨coeffPair r₀ β, hc⟩

end CuspidalizationConstructions

/-! ### 3. Cuspidal Hecke Algebra, Congruence Ideal, and Colon-Ideal Divisibility -/

section CongruenceIdeal

variable {Λ : Type*} [CommRing Λ]
variable {M B Idx : Type*} [AddCommGroup M] [Module Λ M] [AddCommGroup B] [Module Λ B]

/-- Every $\Lambda$-linear functional $\varphi : N \to_{\Lambda} \Lambda$ maps $I \cdot N$ into
$I$. -/
theorem linearForm_mem_ideal_of_mem_smul_top {N : Type*} [AddCommGroup N] [Module Λ N]
    (φ : N →ₗ[Λ] Λ) (I : Ideal Λ) {x : N} (hx : x ∈ I • (⊤ : Submodule Λ N)) : φ x ∈ I := by
  refine Submodule.smul_induction_on hx (fun r hr n _ ↦ ?_) (fun _ _ hy₁ hy₂ ↦ ?_)
  · rw [map_smul, smul_eq_mul]
    exact I.mul_mem_right (φ n) hr
  · rw [map_add]
    exact I.add_mem hy₁ hy₂

/-- Any $\Lambda$-linear endomorphism $f : N \to_{\Lambda} N$ preserves $I \cdot N$. -/
theorem endomorphism_mem_smul_top {N : Type*} [AddCommGroup N] [Module Λ N]
    (f : Module.End Λ N) (I : Ideal Λ) {x : N} (hx : x ∈ I • (⊤ : Submodule Λ N)) :
    f x ∈ I • (⊤ : Submodule Λ N) := by
  refine Submodule.smul_induction_on hx (fun r hr n _ ↦ ?_) (fun _ _ hy₁ hy₂ ↦ ?_)
  · rw [map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · rw [map_add]
    exact Submodule.add_mem _ hy₁ hy₂

/-- Non-vanishing of `mkCuspidalizedForm` modulo any ideal $P \subseteq \Lambda$ containing
$L_{\mathrm{val}}$ and not containing $c_\beta(E)$. -/
theorem quotient_mk_cuspidalizedForm_ne_zero {ct : M →ₗ[Λ] B}
    (coeffPair : M →ₗ[Λ] (Idx → Λ)) {L_val : Λ} {E E_lift : M} {b₀ : B}
    (hE_ct : ct E = L_val • b₀) (hlift_ct : ct E_lift = b₀)
    {P : Ideal Λ} (hLP : L_val ∈ P) {β : Idx} (hβP : coeffPair E β ∉ P) :
    (Submodule.Quotient.mk (mkCuspidalizedForm ct L_val E E_lift b₀ hE_ct hlift_ct) :
        (cuspidalSubmodule ct) ⧸ (P • (⊤ : Submodule Λ (cuspidalSubmodule ct)))) ≠ 0 := by
  intro hzero
  rw [Submodule.Quotient.mk_eq_zero] at hzero
  have hval := linearForm_mem_ideal_of_mem_smul_top (cuspidalCoeffEval ct coeffPair β) P hzero
  rw [cuspidalCoeffEval_apply, coe_mkCuspidalizedForm, coeffPair_cuspidalizedForm] at hval
  have hsum := P.add_mem hval (P.mul_mem_right (coeffPair E_lift β) hLP)
  rw [sub_add_cancel] at hsum
  exact hβP hsum

/-- If $c_\beta(E) \in \Lambda^\times$ and $P \subsetneq \Lambda$ contains $L_{\mathrm{val}}$, then
`mkCuspidalizedForm` has non-zero reduction in $S / P S$. -/
theorem quotient_mk_cuspidalizedForm_ne_zero_of_isUnit {ct : M →ₗ[Λ] B}
    (coeffPair : M →ₗ[Λ] (Idx → Λ)) {L_val : Λ} {E E_lift : M} {b₀ : B}
    (hE_ct : ct E = L_val • b₀) (hlift_ct : ct E_lift = b₀)
    {P : Ideal Λ} (hP_ne_top : P ≠ ⊤) (hLP : L_val ∈ P) {β : Idx}
    (hunit : IsUnit (coeffPair E β)) :
    (Submodule.Quotient.mk (mkCuspidalizedForm ct L_val E E_lift b₀ hE_ct hlift_ct) :
        (cuspidalSubmodule ct) ⧸ (P • (⊤ : Submodule Λ (cuspidalSubmodule ct)))) ≠ 0 :=
  quotient_mk_cuspidalizedForm_ne_zero (β := β) coeffPair hE_ct hlift_ct hLP fun hmem ↦
    hP_ne_top (Ideal.eq_top_of_isUnit_mem P hmem hunit)

/-- The $\Lambda$-adic cuspidal Hecke subalgebra $\mathbb{T}_{\mathrm{cusp}} \subseteq
\mathrm{End}_{\Lambda}(S)$ generated over $\Lambda$ by `cuspidalHeckeOp ct T_op hpres`. -/
@[expose]
def cuspidalHeckeAlgebra (ct : M →ₗ[Λ] B) {ι : Type*} (T_op : ι → (M →ₗ[Λ] M))
    (hpres : IsCuspidalPreserving ct T_op) :
    Subalgebra Λ (Module.End Λ (cuspidalSubmodule ct)) :=
  Algebra.adjoin Λ (Set.range (cuspidalHeckeOp ct T_op hpres))

/-- Bundled $i$-th Hecke generator inside `cuspidalHeckeAlgebra`. -/
@[expose]
def cuspidalHeckeGen (ct : M →ₗ[Λ] B) {ι : Type*} (T_op : ι → (M →ₗ[Λ] M))
    (hpres : IsCuspidalPreserving ct T_op) (i : ι) : cuspidalHeckeAlgebra ct T_op hpres :=
  ⟨cuspidalHeckeOp ct T_op hpres i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

/-- When $T_{\mathrm{op}}$ is pairwise commuting on $M$, `cuspidalHeckeAlgebra` is commutative. -/
theorem cuspidalHeckeAlgebra_mul_comm {ct : M →ₗ[Λ] B} {ι : Type*}
    {T_op : ι → (M →ₗ[Λ] M)} (hpres : IsCuspidalPreserving ct T_op)
    (hcomm : IsCommutingFamily T_op) (x y : cuspidalHeckeAlgebra ct T_op hpres) :
    x * y = y * x := by
  have hcomm_cusp := cuspidalHeckeOp_isCommutingFamily ct T_op hpres hcomm
  have hgen_comm : ∀ (i : ι) (z : Module.End Λ (cuspidalSubmodule ct)),
      z ∈ cuspidalHeckeAlgebra ct T_op hpres →
      cuspidalHeckeOp ct T_op hpres i * z = z * cuspidalHeckeOp ct T_op hpres i := by
    intro i z hz
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨j, rfl⟩
      exact hcomm_cusp i j
    · exact fun r ↦ (Algebra.commutes r (cuspidalHeckeOp ct T_op hpres i)).symm
    · intro u v _ _ hu hv
      rw [mul_add, add_mul, hu, hv]
    · intro u v _ _ hu hv
      rw [← mul_assoc, hu, mul_assoc, hv, ← mul_assoc]
  have hxy :
      (x : Module.End Λ (cuspidalSubmodule ct)) *
          (y : Module.End Λ (cuspidalSubmodule ct)) =
        (y : Module.End Λ (cuspidalSubmodule ct)) *
          (x : Module.End Λ (cuspidalSubmodule ct)) := by
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ x.2
    · rintro _ ⟨i, rfl⟩
      exact hgen_comm i y.1 y.2
    · exact fun r ↦ Algebra.commutes r y.1
    · intro u v _ _ hu hv
      rw [add_mul, mul_add, hu, hv]
    · intro u v _ _ hu hv
      rw [mul_assoc, hv, ← mul_assoc, hu, mul_assoc]
  exact Subtype.ext hxy

/-- The Eisenstein ideal $I_{\mathrm{Eis}} \subseteq \mathbb{T}_{\mathrm{cusp}}$ generated by
$\{T_i|_S - \lambda_{\mathrm{Eis}}(i) \cdot 1 : i \in \iota\}$. -/
@[expose]
def eisensteinIdeal (ct : M →ₗ[Λ] B) {ι : Type*} (T_op : ι → (M →ₗ[Λ] M))
    (hpres : IsCuspidalPreserving ct T_op) (eig : ι → Λ) :
    Ideal (cuspidalHeckeAlgebra ct T_op hpres) :=
  Ideal.span (Set.range fun i : ι ↦
    cuspidalHeckeGen ct T_op hpres i -
      algebraMap Λ (cuspidalHeckeAlgebra ct T_op hpres) (eig i))

/-- The cuspidal Eisenstein congruence ideal $\eta_{\mathrm{Eis}} \subseteq \Lambda$, defined as
the pullback of `eisensteinIdeal` along $\Lambda \to \mathbb{T}_{\mathrm{cusp}}$. -/
@[expose]
def eisensteinCongruenceIdeal (ct : M →ₗ[Λ] B) {ι : Type*} (T_op : ι → (M →ₗ[Λ] M))
    (hpres : IsCuspidalPreserving ct T_op) (eig : ι → Λ) : Ideal Λ :=
  Ideal.comap (algebraMap Λ (cuspidalHeckeAlgebra ct T_op hpres))
    (eisensteinIdeal ct T_op hpres eig)

/-- Every operator $H \in I_{\mathrm{Eis}}$ carries `mkCuspidalizedForm` into
$L_{\mathrm{val}} S$. -/
theorem eisensteinIdeal_apply_cuspidalizedForm_mem {ct : M →ₗ[Λ] B} {ι : Type*}
    {T_op : ι → (M →ₗ[Λ] M)} (hpres : IsCuspidalPreserving ct T_op)
    {eig : ι → Λ} {L_val : Λ} {E E_lift : M} {b₀ : B}
    (hE_eig : IsHeckeEigenform T_op eig E) (hE_ct : ct E = L_val • b₀)
    (hlift_ct : ct E_lift = b₀) (hbdry_eig : ∀ i : ι, ct (T_op i E_lift) = eig i • b₀)
    {H : cuspidalHeckeAlgebra ct T_op hpres}
    (hH : H ∈ eisensteinIdeal ct T_op hpres eig) :
    (H : Module.End Λ (cuspidalSubmodule ct))
        (mkCuspidalizedForm ct L_val E E_lift b₀ hE_ct hlift_ct) ∈
      (Ideal.span {L_val}) • (⊤ : Submodule Λ (cuspidalSubmodule ct)) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hH
  · rintro _ ⟨i, rfl⟩
    exact cuspidalHecke_mkCuspidalizedForm_sub_mem hpres hE_eig hE_ct hlift_ct hbdry_eig i
  · rw [ZeroMemClass.coe_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [AddMemClass.coe_add, LinearMap.add_apply]
    exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    exact endomorphism_mem_smul_top (a : Module.End Λ (cuspidalSubmodule ct))
      (Ideal.span {L_val}) hx

/-- Fundamental colon-ideal divisibility bound (Skinner--Urban 2014, Section 12.2): for every
Fourier index $\beta$, $\eta_{\mathrm{Eis}} + (L_{\mathrm{val}}) \subseteq
(L_{\mathrm{val}} : c_\beta(E))$. -/
theorem eisensteinCongruenceIdeal_le_colon {ct : M →ₗ[Λ] B} {ι : Type*}
    {T_op : ι → (M →ₗ[Λ] M)} (hpres : IsCuspidalPreserving ct T_op)
    (coeffPair : M →ₗ[Λ] (Idx → Λ)) {eig : ι → Λ} {L_val : Λ} {E E_lift : M} {b₀ : B}
    (hE_eig : IsHeckeEigenform T_op eig E) (hE_ct : ct E = L_val • b₀)
    (hlift_ct : ct E_lift = b₀) (hbdry_eig : ∀ i : ι, ct (T_op i E_lift) = eig i • b₀) (β : Idx) :
    eisensteinCongruenceIdeal ct T_op hpres eig ⊔ Ideal.span {L_val} ≤
      (Ideal.span {L_val}).colon {coeffPair E β} := by
  rw [sup_le_iff]
  constructor
  · intro r hr
    rw [Submodule.mem_colon_singleton, smul_eq_mul]
    have hrF :
        r • mkCuspidalizedForm ct L_val E E_lift b₀ hE_ct hlift_ct ∈
          (Ideal.span {L_val}) • (⊤ : Submodule Λ (cuspidalSubmodule ct)) :=
      eisensteinIdeal_apply_cuspidalizedForm_mem hpres hE_eig hE_ct hlift_ct hbdry_eig hr
    have hval := linearForm_mem_ideal_of_mem_smul_top (cuspidalCoeffEval ct coeffPair β)
      (Ideal.span {L_val}) hrF
    rw [map_smul, cuspidalCoeffEval_apply, coe_mkCuspidalizedForm, coeffPair_cuspidalizedForm,
      smul_eq_mul, mul_sub] at hval
    have hmul : r * (L_val * coeffPair E_lift β) ∈ Ideal.span {L_val} :=
      Ideal.mem_span_singleton.mpr ⟨r * coeffPair E_lift β, by ring⟩
    have hsum := (Ideal.span {L_val}).add_mem hval hmul
    rwa [sub_add_cancel] at hsum
  · intro r hr
    rw [Submodule.mem_colon_singleton, smul_eq_mul]
    exact (Ideal.span {L_val}).mul_mem_right (coeffPair E β) hr

/-- When $c_\beta(E)$ is a unit in $\Lambda$, $\eta_{\mathrm{Eis}} \subseteq (L_{\mathrm{val}})$. -/
theorem eisensteinCongruenceIdeal_le_span_of_isUnit {ct : M →ₗ[Λ] B} {ι : Type*}
    {T_op : ι → (M →ₗ[Λ] M)} (hpres : IsCuspidalPreserving ct T_op)
    (coeffPair : M →ₗ[Λ] (Idx → Λ)) {eig : ι → Λ} {L_val : Λ} {E E_lift : M} {b₀ : B}
    (hE_eig : IsHeckeEigenform T_op eig E) (hE_ct : ct E = L_val • b₀)
    (hlift_ct : ct E_lift = b₀) (hbdry_eig : ∀ i : ι, ct (T_op i E_lift) = eig i • b₀)
    {β : Idx} (hunit : IsUnit (coeffPair E β)) :
    eisensteinCongruenceIdeal ct T_op hpres eig ≤ Ideal.span {L_val} := by
  intro r hr
  have hcol := (eisensteinCongruenceIdeal_le_colon hpres coeffPair hE_eig hE_ct hlift_ct
    hbdry_eig β) (Submodule.mem_sup_left hr)
  rw [Submodule.mem_colon_singleton, smul_eq_mul] at hcol
  rcases hunit with ⟨u, hu⟩
  rw [← hu] at hcol
  have hmul := (Ideal.span {L_val}).mul_mem_right (↑u⁻¹ : Λ) hcol
  rwa [mul_assoc, Units.mul_inv, mul_one] at hmul

/-- The Eisenstein augmentation submodule $I_{\mathrm{Eis}} \cdot S \subseteq S$. -/
@[expose]
def eisensteinKernelSubmodule (ct : M →ₗ[Λ] B) {ι : Type*} (T_op : ι → (M →ₗ[Λ] M))
    (hpres : IsCuspidalPreserving ct T_op) (eig : ι → Λ) :
    Submodule Λ (cuspidalSubmodule ct) :=
  ⨆ i : ι, LinearMap.range (cuspidalHeckeOp ct T_op hpres i - eig i • LinearMap.id)

/-- The module-level Eisenstein congruence coinvariant quotient
$S / (I_{\mathrm{Eis}} S + L_{\mathrm{val}} S)$. -/
abbrev eisensteinCongruenceQuotient (ct : M →ₗ[Λ] B) {ι : Type*} (T_op : ι → (M →ₗ[Λ] M))
    (hpres : IsCuspidalPreserving ct T_op) (eig : ι → Λ) (L_val : Λ) : Type _ :=
  (cuspidalSubmodule ct) ⧸
    (eisensteinKernelSubmodule ct T_op hpres eig ⊔
      (Ideal.span {L_val}) • (⊤ : Submodule Λ (cuspidalSubmodule ct)))

/-- Whenever the $\beta$-th cuspidal Fourier functional respects the Eisenstein eigensystem modulo
$(L_{\mathrm{val}})$, the $\Lambda$-annihilator of $S / (I_{\mathrm{Eis}} S + L_{\mathrm{val}} S)$
is contained in $(L_{\mathrm{val}} : c_\beta(E))$. -/
theorem annihilator_eisensteinCongruenceQuotient_le_colon {ct : M →ₗ[Λ] B} {ι : Type*}
    {T_op : ι → (M →ₗ[Λ] M)} (hpres : IsCuspidalPreserving ct T_op)
    (coeffPair : M →ₗ[Λ] (Idx → Λ)) {eig : ι → Λ} {L_val : Λ} {E E_lift : M} {b₀ : B}
    (hE_ct : ct E = L_val • b₀) (hlift_ct : ct E_lift = b₀) {β : Idx}
    (hcoeff_eig : ∀ (i : ι) (s : cuspidalSubmodule ct),
      coeffPair (T_op i s) β - eig i * coeffPair (s : M) β ∈ Ideal.span {L_val}) :
    Module.annihilator Λ (eisensteinCongruenceQuotient ct T_op hpres eig L_val) ≤
      (Ideal.span {L_val}).colon {coeffPair E β} := by
  intro r hr
  rw [Module.mem_annihilator] at hr
  let F := mkCuspidalizedForm ct L_val E E_lift b₀ hE_ct hlift_ct
  have hq : r • (Submodule.Quotient.mk F :
      eisensteinCongruenceQuotient ct T_op hpres eig L_val) = 0 := hr (Submodule.Quotient.mk F)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
  let modMap : cuspidalSubmodule ct →ₗ[Λ] Λ ⧸ Ideal.span {L_val} :=
    (Ideal.span {L_val}).mkQ.comp (cuspidalCoeffEval ct coeffPair β)
  have hsub_le : eisensteinKernelSubmodule ct T_op hpres eig ⊔
      (Ideal.span {L_val}) • (⊤ : Submodule Λ (cuspidalSubmodule ct)) ≤ LinearMap.ker modMap := by
    rw [sup_le_iff]
    constructor
    · rw [eisensteinKernelSubmodule, iSup_le_iff]
      intro i
      rintro _ ⟨s, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      change coeffPair (T_op i s - eig i • (s : M)) β ∈ Ideal.span {L_val}
      rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact hcoeff_eig i s
    · intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact linearForm_mem_ideal_of_mem_smul_top (cuspidalCoeffEval ct coeffPair β)
        (Ideal.span {L_val}) hx
  have hker := hsub_le hq
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, map_smul, cuspidalCoeffEval_apply, coe_mkCuspidalizedForm,
    coeffPair_cuspidalizedForm, smul_eq_mul, mul_sub] at hker
  rw [Submodule.mem_colon_singleton, smul_eq_mul]
  have hmul : r * (L_val * coeffPair E_lift β) ∈ Ideal.span {L_val} :=
    Ideal.mem_span_singleton.mpr ⟨r * coeffPair E_lift β, by ring⟩
  have hsum := (Ideal.span {L_val}).add_mem hker hmul
  rwa [sub_add_cancel] at hsum

end CongruenceIdeal

/-! ### 4. Concrete $q$-Expansion Realizations over $\mathbb{Z}[X]$ and $\mathbb{Z}_p$ -/

section QExpansionRealizations

/-- Constant-term map $f \mapsto a_0(f)$ on formal $q$-expansions $R\llbracket q \rrbracket$. -/
@[expose]
def qExpConstantTerm (R : Type*) [CommRing R] : R⟦X⟧ →ₗ[R] R := PowerSeries.coeff 0

/-- Constant-lift section $r \mapsto r \cdot 1$ from $R$ into $R\llbracket q \rrbracket$. -/
@[expose]
def qExpConstantSection (R : Type*) [CommRing R] : R →ₗ[R] R⟦X⟧ :=
  LinearMap.toSpanSingleton R R⟦X⟧ (1 : R⟦X⟧)

/-- `qExpConstantSection R` is a right inverse to `qExpConstantTerm R`. -/
theorem qExpConstantTerm_comp_section (R : Type*) [CommRing R] :
    (qExpConstantTerm R).comp (qExpConstantSection R) = LinearMap.id := by
  apply LinearMap.ext
  intro r
  change PowerSeries.coeff 0 (r • (1 : R⟦X⟧)) = r
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_zero_one, smul_eq_mul, mul_one]

/-- Full Fourier coefficient map $R\llbracket q \rrbracket \to_R (\mathbb{N} \to R)$. -/
@[expose]
def qExpCoeffPair (R : Type*) [CommRing R] : R⟦X⟧ →ₗ[R] (ℕ → R) where
  toFun f n := PowerSeries.coeff n f
  map_add' f g := funext fun n ↦ map_add (PowerSeries.coeff n) f g
  map_smul' r f := funext fun n ↦ map_smul (PowerSeries.coeff n) r f

/-- `qExpCoeffPair R` satisfies the faithful $q$-expansion principle over any commutative ring. -/
theorem qExpCoeffPair_isFaithfulExpansion (R : Type*) [CommRing R] :
    IsFaithfulExpansion (qExpCoeffPair R) := by
  intro f hf
  ext n
  rw [map_zero]
  exact hf n

/-- The set $\{n \in \mathbb{N} : 1 \le n\}$ of positive interior $q$-expansion indices. -/
@[expose]
def qExpInteriorIdx : Set ℕ := {n : ℕ | 1 ≤ n}

/-- Membership criterion for `qExpInteriorIdx`. -/
theorem mem_qExpInteriorIdx_iff (n : ℕ) : n ∈ qExpInteriorIdx ↔ 1 ≤ n := Iff.rfl

/-- Normalized constant boundary lift $1 \in R\llbracket q \rrbracket$. -/
@[expose]
def qExpBoundaryLift (R : Type*) [CommRing R] : R⟦X⟧ := 1

/-- `qExpBoundaryLift R` vanishes on `qExpInteriorIdx`. -/
theorem qExpBoundaryLift_vanishesOnIndices (R : Type*) [CommRing R] :
    VanishesOnIndices (qExpCoeffPair R) qExpInteriorIdx (qExpBoundaryLift R) := by
  intro n hn
  change PowerSeries.coeff n (1 : R⟦X⟧) = 0
  have hne : n ≠ 0 := by
    change 1 ≤ n at hn
    omega
  rw [PowerSeries.coeff_one, ite_eq_right hne]

/-- Model Eisenstein $q$-expansion $E = L_{\mathrm{val}} + u \cdot q$ in
$R\llbracket q \rrbracket$. -/
@[expose]
def qExpEisensteinSeries {R : Type*} [CommRing R] (L_val u : R) : R⟦X⟧ :=
  L_val • (1 : R⟦X⟧) + u • (PowerSeries.X : R⟦X⟧)

/-- Constant term and first Fourier coefficient of `qExpEisensteinSeries`. -/
theorem qExpEisensteinSeries_coeffs {R : Type*} [CommRing R] (L_val u : R) :
    qExpConstantTerm R (qExpEisensteinSeries L_val u) = L_val • (1 : R) ∧
      qExpCoeffPair R (qExpEisensteinSeries L_val u) 1 = u := by
  constructor
  · change PowerSeries.coeff 0 (L_val • (1 : R⟦X⟧) + u • (PowerSeries.X : R⟦X⟧)) = L_val • 1
    rw [map_add, map_smul, map_smul, PowerSeries.coeff_zero_one, PowerSeries.coeff_zero_X,
      smul_zero, add_zero]
  · change PowerSeries.coeff 1 (L_val • (1 : R⟦X⟧) + u • (PowerSeries.X : R⟦X⟧)) = u
    rw [map_add, map_smul, map_smul, PowerSeries.coeff_one, ite_eq_right one_ne_zero, smul_zero,
      zero_add, PowerSeries.coeff_one_X, smul_eq_mul, mul_one]

/-- Commuting family of $R$-linear Hecke operators on $R\llbracket q \rrbracket$ acting on
cuspidal series by $\lambda(i) - b(i) L_{\mathrm{val}}$ and admitting `qExpEisensteinSeries`
as an exact $\lambda$-eigenform. -/
@[expose]
def qExpHeckeFamily {R : Type*} [CommRing R] (L_val u : R) {ι : Type*}
    (eig b : ι → R) (i : ι) : R⟦X⟧ →ₗ[R] R⟦X⟧ :=
  (eig i - b i * L_val) • cuspidalProjOfSection (qExpConstantTerm R) (qExpConstantSection R) +
    (u * b i) • ((LinearMap.toSpanSingleton R R⟦X⟧ (PowerSeries.X : R⟦X⟧)).comp
      (qExpConstantTerm R)) +
    eig i • ((qExpConstantSection R).comp (qExpConstantTerm R))

/-- Action of `qExpHeckeFamily` on $1 \in R\llbracket q \rrbracket$. -/
theorem qExpHeckeFamily_one {R : Type*} [CommRing R] (L_val u : R) {ι : Type*}
    (eig b : ι → R) (i : ι) :
    qExpHeckeFamily L_val u eig b i (1 : R⟦X⟧) =
      (u * b i) • (PowerSeries.X : R⟦X⟧) + eig i • (1 : R⟦X⟧) := by
  change (eig i - b i * L_val) • (1 - qExpConstantTerm R 1 • (1 : R⟦X⟧)) +
    (u * b i) • (qExpConstantTerm R 1 • (PowerSeries.X : R⟦X⟧)) +
    eig i • (qExpConstantTerm R 1 • (1 : R⟦X⟧)) = _
  have hc1 : qExpConstantTerm R (1 : R⟦X⟧) = 1 := PowerSeries.coeff_zero_one
  rw [hc1, one_smul, one_smul, sub_self, smul_zero, zero_add]

/-- `qExpHeckeFamily` preserves the cuspidal submodule $\ker(a_0) = q R\llbracket q \rrbracket$. -/
theorem qExpHeckeFamily_isCuspidalPreserving {R : Type*} [CommRing R] (L_val u : R)
    {ι : Type*} (eig b : ι → R) :
    IsCuspidalPreserving (qExpConstantTerm R) (qExpHeckeFamily L_val u eig b) := by
  intro i f hf
  have hf0 : qExpConstantTerm R f = 0 := hf
  rw [mem_cuspidalSubmodule_iff]
  change qExpConstantTerm R
    ((eig i - b i * L_val) • cuspidalProjOfSection (qExpConstantTerm R) (qExpConstantSection R) f +
      (u * b i) • (qExpConstantTerm R f • (PowerSeries.X : R⟦X⟧)) +
      eig i • (qExpConstantTerm R f • (1 : R⟦X⟧))) = 0
  rw [hf0, zero_smul, zero_smul, smul_zero, smul_zero, add_zero, add_zero, map_smul]
  have hmem := cuspidalProjOfSection_mem_cuspidalSubmodule (qExpConstantTerm_comp_section R) f
  have hct0 : qExpConstantTerm R
      (cuspidalProjOfSection (qExpConstantTerm R) (qExpConstantSection R) f) = 0 := hmem
  rw [hct0, smul_zero]

/-- On any cuspidal series $s \in \ker(a_0)$, `qExpHeckeFamily` acts as $\lambda(i) - b(i)
L_{\mathrm{val}}$. -/
theorem qExpHeckeFamily_apply_of_mem_cuspidal {R : Type*} [CommRing R] (L_val u : R)
    {ι : Type*} (eig b : ι → R) (i : ι) {s : R⟦X⟧}
    (hs : s ∈ cuspidalSubmodule (qExpConstantTerm R)) :
    qExpHeckeFamily L_val u eig b i s = (eig i - b i * L_val) • s := by
  have hs0 : qExpConstantTerm R s = 0 := hs
  change (eig i - b i * L_val) •
      cuspidalProjOfSection (qExpConstantTerm R) (qExpConstantSection R) s +
    (u * b i) • (qExpConstantTerm R s • (PowerSeries.X : R⟦X⟧)) +
    eig i • (qExpConstantTerm R s • (1 : R⟦X⟧)) = _
  rw [hs0, zero_smul, zero_smul, smul_zero, smul_zero, add_zero, add_zero,
    cuspidalProjOfSection_eq_self_of_mem _ hs]

/-- `qExpHeckeFamily` is a pairwise commuting family of $R$-linear operators. -/
theorem qExpHeckeFamily_isCommutingFamily {R : Type*} [CommRing R] (L_val u : R)
    {ι : Type*} (eig b : ι → R) : IsCommutingFamily (qExpHeckeFamily L_val u eig b) := by
  intro i j
  apply LinearMap.ext
  intro f
  let c₀ := qExpConstantTerm R
  let fc := cuspidalProjOfSection c₀ (qExpConstantSection R) f
  have hfc : fc ∈ cuspidalSubmodule c₀ :=
    cuspidalProjOfSection_mem_cuspidalSubmodule (qExpConstantTerm_comp_section R) f
  have hsplit : f = fc + c₀ f • (1 : R⟦X⟧) := by
    change f = (f - c₀ f • (1 : R⟦X⟧)) + c₀ f • (1 : R⟦X⟧)
    rw [sub_add_cancel]
  have hX : (PowerSeries.X : R⟦X⟧) ∈ cuspidalSubmodule c₀ := PowerSeries.coeff_zero_X
  change qExpHeckeFamily L_val u eig b i (qExpHeckeFamily L_val u eig b j f) =
    qExpHeckeFamily L_val u eig b j (qExpHeckeFamily L_val u eig b i f)
  conv_lhs => rw [hsplit]
  conv_rhs => rw [hsplit]
  rw [map_add, map_smul, map_add, map_smul, map_add, map_smul, map_add, map_smul,
    qExpHeckeFamily_apply_of_mem_cuspidal L_val u eig b j hfc,
    qExpHeckeFamily_apply_of_mem_cuspidal L_val u eig b i hfc, map_smul, map_smul,
    qExpHeckeFamily_apply_of_mem_cuspidal L_val u eig b i hfc,
    qExpHeckeFamily_apply_of_mem_cuspidal L_val u eig b j hfc,
    qExpHeckeFamily_one L_val u eig b j, qExpHeckeFamily_one L_val u eig b i,
    map_add, map_smul, map_smul, map_add, map_smul, map_smul,
    qExpHeckeFamily_apply_of_mem_cuspidal L_val u eig b i hX,
    qExpHeckeFamily_apply_of_mem_cuspidal L_val u eig b j hX,
    qExpHeckeFamily_one L_val u eig b i, qExpHeckeFamily_one L_val u eig b j]
  simp only [smul_add, smul_smul]
  have hmul1 : (eig i - b i * L_val) * (eig j - b j * L_val) =
      (eig j - b j * L_val) * (eig i - b i * L_val) := by ring
  have hmul2 : c₀ f * (u * b j * (eig i - b i * L_val)) + c₀ f * (eig j * (u * b i)) =
      c₀ f * (u * b i * (eig j - b j * L_val)) + c₀ f * (eig i * (u * b j)) := by ring
  have hmul3 : c₀ f * (eig j * eig i) = c₀ f * (eig i * eig j) := by ring
  have rearr : ∀ (x y z w : R⟦X⟧), x + (y + (z + w)) = x + (y + z) + w := fun _ _ _ _ ↦ by abel
  rw [hmul1, rearr, rearr, ← add_smul, ← add_smul, hmul2, hmul3]

/-- `qExpEisensteinSeries L_val u` is an exact Hecke eigenform of `qExpHeckeFamily`. -/
theorem qExpEisensteinSeries_isHeckeEigenform {R : Type*} [CommRing R] (L_val u : R)
    {ι : Type*} (eig b : ι → R) :
    IsHeckeEigenform (qExpHeckeFamily L_val u eig b) eig (qExpEisensteinSeries L_val u) := by
  intro i
  have hX : (PowerSeries.X : R⟦X⟧) ∈ cuspidalSubmodule (qExpConstantTerm R) :=
    PowerSeries.coeff_zero_X
  rw [qExpEisensteinSeries, map_add, map_smul, map_smul,
    qExpHeckeFamily_apply_of_mem_cuspidal L_val u eig b i hX, qExpHeckeFamily_one]
  simp only [smul_add, smul_smul]
  have heq1 : L_val * eig i = eig i * L_val := mul_comm L_val (eig i)
  have heq2 : L_val * (u * b i) + u * (eig i - b i * L_val) = eig i * u := by ring
  have rearr : ∀ (x y z : R⟦X⟧), (x + y) + z = y + (x + z) := fun _ _ _ ↦ by abel
  rw [heq1, rearr, ← add_smul, heq2]

/-- Exact congruence-ideal computation for `qExpHeckeFamily`: whenever $u \in R^\times$ and some
$i_0$ satisfies $b(i_0) = 1$, the cuspidal congruence ideal equals $(L_{\mathrm{val}})$. -/
theorem qExpHeckeFamily_congruenceIdeal_eq_span {R : Type*} [CommRing R]
    (L_val : R) {u : R} (hu : IsUnit u) {ι : Type*} (eig b : ι → R) {i₀ : ι} (hb₀ : b i₀ = 1) :
    eisensteinCongruenceIdeal (qExpConstantTerm R) (qExpHeckeFamily L_val u eig b)
      (qExpHeckeFamily_isCuspidalPreserving L_val u eig b) eig = Ideal.span {L_val} := by
  let hpres := qExpHeckeFamily_isCuspidalPreserving L_val u eig b
  rcases qExpEisensteinSeries_coeffs L_val u with ⟨hE_ct, hc1_E⟩
  apply le_antisymm
  · have hlift_ct : qExpConstantTerm R (qExpBoundaryLift R) = (1 : R) := PowerSeries.coeff_zero_one
    have hbdry_eig : ∀ i : ι,
        qExpConstantTerm R (qExpHeckeFamily L_val u eig b i (qExpBoundaryLift R)) =
          eig i • (1 : R) := fun i ↦ by
      change PowerSeries.coeff 0 (qExpHeckeFamily L_val u eig b i 1) = eig i • 1
      rw [qExpHeckeFamily_one, map_add, map_smul, map_smul, PowerSeries.coeff_zero_X,
        PowerSeries.coeff_zero_one, smul_zero, zero_add]
    have hunit_c1 : IsUnit (qExpCoeffPair R (qExpEisensteinSeries L_val u) 1) := by rwa [hc1_E]
    exact eisensteinCongruenceIdeal_le_span_of_isUnit hpres (qExpCoeffPair R)
      (qExpEisensteinSeries_isHeckeEigenform L_val u eig b) hE_ct hlift_ct hbdry_eig hunit_c1
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    change algebraMap R _ L_val ∈ eisensteinIdeal (qExpConstantTerm R)
      (qExpHeckeFamily L_val u eig b) hpres eig
    have hgen_eq :
        cuspidalHeckeGen (qExpConstantTerm R) (qExpHeckeFamily L_val u eig b) hpres i₀ -
          algebraMap R _ (eig i₀) = -algebraMap R _ L_val := by
      refine Subtype.ext (LinearMap.ext fun s ↦ Subtype.ext ?_)
      change qExpHeckeFamily L_val u eig b i₀ (s : R⟦X⟧) - eig i₀ • (s : R⟦X⟧) =
        -(L_val • (s : R⟦X⟧))
      rw [qExpHeckeFamily_apply_of_mem_cuspidal L_val u eig b i₀ s.2, hb₀, one_mul, sub_smul,
        sub_sub_cancel_left]
    have hmem_neg : -algebraMap R _ L_val ∈ eisensteinIdeal (qExpConstantTerm R)
        (qExpHeckeFamily L_val u eig b) hpres eig := by
      rw [← hgen_eq]
      exact Ideal.subset_span ⟨i₀, rfl⟩
    simpa only [neg_neg] using (eisensteinIdeal (qExpConstantTerm R)
      (qExpHeckeFamily L_val u eig b) hpres eig).neg_mem hmem_neg

/-- Concrete unconditional realization on polynomial $q$-expansions
$\mathbb{Z}[X]\llbracket q \rrbracket$ with $L_{\mathrm{val}} = X$ and exact congruence ideal
$(X) \subsetneq \mathbb{Z}[X]$. -/
theorem polyIntQExp_congruenceIdeal_eq_span_X :
    let R := Polynomial ℤ
    let L_val : R := Polynomial.X
    let eig : Unit → R := fun _ ↦ Polynomial.X + 1
    let b : Unit → R := fun _ ↦ 1
    let T_op := qExpHeckeFamily L_val 1 eig b
    let hpres := qExpHeckeFamily_isCuspidalPreserving L_val 1 eig b
    IsFaithfulExpansion (qExpCoeffPair R) ∧
      IsCommutingFamily T_op ∧
      IsHeckeEigenform T_op eig (qExpEisensteinSeries L_val 1) ∧
      VanishesOnIndices (qExpCoeffPair R) qExpInteriorIdx (qExpBoundaryLift R) ∧
      eisensteinCongruenceIdeal (qExpConstantTerm R) T_op hpres eig = Ideal.span {L_val} ∧
      eisensteinCongruenceIdeal (qExpConstantTerm R) T_op hpres eig ≠ ⊤ := by
  intro R L_val eig b T_op hpres
  have heq := qExpHeckeFamily_congruenceIdeal_eq_span L_val isUnit_one eig b (i₀ := ()) rfl
  refine ⟨qExpCoeffPair_isFaithfulExpansion R, qExpHeckeFamily_isCommutingFamily L_val 1 eig b,
    qExpEisensteinSeries_isHeckeEigenform L_val 1 eig b, qExpBoundaryLift_vanishesOnIndices R,
    heq, ?_⟩
  rw [heq, Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
  rintro ⟨q, hq⟩
  have h0 : Polynomial.eval 0 (1 : Polynomial ℤ) = Polynomial.eval 0 (Polynomial.X * q) :=
    congr_arg (Polynomial.eval 0) hq
  rw [Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X, zero_mul] at h0
  exact one_ne_zero h0

/-- Concrete unconditional realization on $p$-adic $q$-expansions
$\mathbb{Z}_p\llbracket q \rrbracket$ with $L_{\mathrm{val}} = p^m$ ($m \ge 1$) and exact
congruence ideal $(p^m) \subsetneq \mathbb{Z}_p$. -/
theorem padicIntQExp_congruenceIdeal_eq_span_pow (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m) :
    let R := ℤ_[p]
    let L_val : R := (p : ℤ_[p]) ^ m
    let eig : Unit → R := fun _ ↦ 1 + (p : ℤ_[p])
    let b : Unit → R := fun _ ↦ 1
    let T_op := qExpHeckeFamily L_val 1 eig b
    let hpres := qExpHeckeFamily_isCuspidalPreserving L_val 1 eig b
    IsFaithfulExpansion (qExpCoeffPair R) ∧
      IsCommutingFamily T_op ∧
      IsHeckeEigenform T_op eig (qExpEisensteinSeries L_val 1) ∧
      VanishesOnIndices (qExpCoeffPair R) qExpInteriorIdx (qExpBoundaryLift R) ∧
      eisensteinCongruenceIdeal (qExpConstantTerm R) T_op hpres eig = Ideal.span {L_val} ∧
      eisensteinCongruenceIdeal (qExpConstantTerm R) T_op hpres eig ≠ ⊤ := by
  intro R L_val eig b T_op hpres
  have heq := qExpHeckeFamily_congruenceIdeal_eq_span L_val isUnit_one eig b (i₀ := ()) rfl
  refine ⟨qExpCoeffPair_isFaithfulExpansion R, qExpHeckeFamily_isCommutingFamily L_val 1 eig b,
    qExpEisensteinSeries_isHeckeEigenform L_val 1 eig b, qExpBoundaryLift_vanishesOnIndices R,
    heq, ?_⟩
  rw [heq, Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
  intro hdvd
  have hu : IsUnit ((p : ℤ_[p]) ^ m) := isUnit_of_dvd_one hdvd
  rw [PadicInt.isUnit_iff, norm_pow, PadicInt.norm_p] at hu
  have hp_lt : ((p : ℝ)⁻¹) < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hpow_lt : ((p : ℝ)⁻¹) ^ m < 1 := pow_lt_one₀ (by positivity) hp_lt (by omega)
  linarith

end QExpansionRealizations

end PaperLib.NumberTheory.Iwasawa.CongruenceIdeal.Congruence
