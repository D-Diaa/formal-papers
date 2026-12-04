module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.OddMetacyclicAction
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.SplitCyclicBase

import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.HomocyclicLayer
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.Tower

/-!
# Odd-Prime Metacyclic Coprime Layer Realization for Sonn's Proof

This module realizes arbitrary finite metacyclic odd $p$-group semidirect layers
$P \rtimes_\varphi \mathrm{Gal}(K/\mathbb{Q})$ ($p \ge 3$ prime,
$\gcd(|\mathrm{Gal}(K/\mathbb{Q})|, p) = 1$) over any finite totally real Galois extension
$K/\mathbb{Q}$ unramified at $p$, following J. Sonn's rational solvable admissibility theorem
(*$\mathbb{Q}$-admissibility of solvable groups*, Journal of Algebra **84** (1983), 411–419):

1. **Semidirect-product transport and relative quotient subfield extraction**:
   - `semidirectCongrLeft` transports
     $P_1 \rtimes_{\varphi_1} \Gamma \simeq^* P_2 \rtimes_{\varphi_2} \Gamma$ along a
     $\Gamma$-equivariant isomorphism $P_1 \simeq^* P_2$ while preserving right coordinates.
   - `exists_relative_subfield_of_surjective` refines `exists_subfield_of_surjective` over an
     intermediate base field $K \le E$ when the surjection
     $\pi : G \twoheadrightarrow P \rtimes_\varphi \mathrm{Gal}(K/\mathbb{Q})$ preserves projection
     onto $\mathrm{Gal}(K/\mathbb{Q})$, yielding $K \le L \le E$,
     $\mathrm{Gal}(L/\mathbb{Q}) \simeq^* P \rtimes_\varphi \mathrm{Gal}(K/\mathbb{Q})$ compatible
     with `restrictNormal K`, complete splitting over $K$ at all primes where $E/K$ splits
     completely, and downward transfer of `HasDoubleSylowPlace E p`.
2. **Four-case realization along `odd_metacyclic_coprime_cases`**:
   - **Case 1 (cyclic $P$)**: realized in one step via `exists_split_cyclic_primePow_over_base` with
     $\sigma_0 = 1$.
   - **Case 2 (homocyclic rank-two $P \simeq (\mathbb{Z}/p^k\mathbb{Z})^2$, $k \ge 1$)**: discharged
     unconditionally via `exists_homocyclic_rankTwo_realization`.
   - **Case 3 ($\Gamma$-invariant direct product $P \simeq A \times B$ of cyclic $p$-subgroups)**:
     realized as an iterated two-step split cyclic tower $K \le K_1 \le L$ via
     `exists_split_cyclic_primePow_over_base` ($K_1/K$ for $B$ avoiding $\{p\} \cup B_0$ with
     $\sigma_0 = 1$, followed by $L/K_1$ for $A$ with $\sigma_0$ generating
     $\mathrm{Gal}(K_1/K) \simeq \mathbb{Z}/p^b\mathbb{Z}$ so local degrees at two split primes
     reach $p^a \cdot p^b = |P|$).
   - **Case 4 (non-abelian cyclic-by-cyclic cover $\mathbb{Z}/p^m\mathbb{Z} \rtimes
     (\mathbb{Z}/p^{m+n}\mathbb{Z} \times \Gamma) \twoheadrightarrow P \rtimes_\varphi \Gamma$)**:
     realized by first extending $K$ to $K_1$ with $\mathrm{Gal}(K_1/\mathbb{Q}) \simeq
     \mathbb{Z}/p^{m+n}\mathbb{Z} \times \mathrm{Gal}(K/\mathbb{Q})$ unramified at $p$, realizing
     $E/K_1$ with $\sigma_0$ of order $p^{m+n}$ so local degrees reach $p^{2m+n}$, and extracting
     $K \le L \le E$ along $\pi$ via `exists_relative_subfield_of_surjective`.

## Main declarations

- `TauCeti.Algebra.SchacherSonnProof.exists_relative_subfield_of_surjective`
- `TauCeti.Algebra.SchacherSonnProof.hasDoubleSylowPlaces_of_coprime_pExtension`
- `TauCeti.Algebra.SchacherSonnProof.exists_odd_metacyclic_coprime_realization_of_homocyclic`
- `TauCeti.Algebra.SchacherSonnProof.exists_odd_metacyclic_coprime_realization`
-/

public section
noncomputable section

open IntermediateField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Module NumberField
open scoped NumberField AdicCompletionExtension Pointwise

namespace TauCeti.Algebra.SchacherSonnProof

/-! ### 1. Group-theoretic semidirect transport helpers -/

private def zmodPowHomOdd {G : Type*} [Group G] {M : ℕ} [NeZero M] (g : G) (hg : g ^ M = 1) :
    Multiplicative (ZMod M) →* G where
  toFun z := g ^ z.toAdd.val
  map_one' := by change g ^ (0 : ZMod M).val = 1; simp
  map_mul' x y := by
    have hmod : ∀ t : ℕ, g ^ (t % M) = g ^ t := fun t ↦ by
      conv_rhs => rw [← Nat.div_add_mod t M, pow_add, pow_mul, hg, one_pow, one_mul]
    change g ^ (x.toAdd + y.toAdd).val = g ^ x.toAdd.val * g ^ y.toAdd.val
    rw [ZMod.val_add, hmod, pow_add]

private lemma nonempty_zmodMulEquiv_of_isCyclic {C : Type*} [Group C] [Finite C] [IsCyclic C]
    {M : ℕ} [NeZero M] (hcard : Nat.card C = M) :
    Nonempty (Multiplicative (ZMod M) ≃* C) := by
  obtain ⟨g, hg_gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic C›
  have hg_pow : g ^ M = 1 := hcard ▸ pow_card_eq_one'
  have hsurj : Function.Surjective (zmodPowHomOdd g hg_pow) := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hg_gen, Subgroup.zpowers_le]
    refine ⟨Multiplicative.ofAdd (1 : ZMod M), ?_⟩
    change g ^ (1 : ZMod M).val = g
    have hmod : g ^ (1 % M) = g ^ 1 := by
      conv_rhs => rw [← Nat.div_add_mod 1 M, pow_add, pow_mul, hg_pow, one_pow, one_mul]
    rw [ZMod.val_one_eq_one_mod, hmod, pow_one]
  let _ := Fintype.ofFinite C
  have hbij : Function.Bijective (zmodPowHomOdd g hg_pow) := by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, hcard]
  exact ⟨MulEquiv.ofBijective (zmodPowHomOdd g hg_pow) hbij⟩

private def semidirectCongrLeft {P₁ P₂ Γ : Type*} [Group P₁] [Group P₂] [Group Γ]
    {φ₁ : Γ →* MulAut P₁} {φ₂ : Γ →* MulAut P₂}
    (eP : P₁ ≃* P₂)
    (heq : ∀ (γ : Γ) (x : P₁), eP (φ₁ γ x) = φ₂ γ (eP x)) :
    P₁ ⋊[φ₁] Γ ≃* P₂ ⋊[φ₂] Γ :=
  SemidirectProduct.congr eP (MulEquiv.refl Γ) fun γ ↦ MulEquiv.ext (heq γ)

@[simp]
private lemma semidirectCongrLeft_right {P₁ P₂ Γ : Type*} [Group P₁] [Group P₂] [Group Γ]
    {φ₁ : Γ →* MulAut P₁} {φ₂ : Γ →* MulAut P₂}
    (eP : P₁ ≃* P₂)
    (heq : ∀ (γ : Γ) (x : P₁), eP (φ₁ γ x) = φ₂ γ (eP x))
    (g : P₁ ⋊[φ₁] Γ) :
    (semidirectCongrLeft eP heq g).right = g.right := rfl

private def subgroupInvariantAut {P Γ : Type*} [Group P] [Group Γ]
    (φ : Γ →* MulAut P) (A : Subgroup P)
    (hA_inv : ∀ γ : Γ, A.map (φ γ).toMonoidHom = A) :
    Γ →* MulAut A where
  toFun γ :=
    { toFun := fun x ↦ ⟨φ γ x.1,
        SetLike.ext_iff.mp (hA_inv γ) _ |>.mp (Subgroup.mem_map_of_mem (φ γ).toMonoidHom x.2)⟩
      invFun := fun x ↦ ⟨(φ γ⁻¹) x.1,
        SetLike.ext_iff.mp (hA_inv γ⁻¹) _ |>.mp
          (Subgroup.mem_map_of_mem (φ γ⁻¹).toMonoidHom x.2)⟩
      left_inv := fun x ↦ Subtype.ext (by
        change (φ γ⁻¹) (φ γ x.1) = x.1
        rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply])
      right_inv := fun x ↦ Subtype.ext (by
        change φ γ ((φ γ⁻¹) x.1) = x.1
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply])
      map_mul' := fun x y ↦ Subtype.ext (map_mul (φ γ) x.1 y.1) }
  map_one' := MulEquiv.ext fun x ↦ Subtype.ext (by change φ 1 x.1 = x.1; rw [map_one]; rfl)
  map_mul' γ₁ γ₂ := MulEquiv.ext fun x ↦ Subtype.ext (by
    change φ (γ₁ * γ₂) x.1 = φ γ₁ (φ γ₂ x.1)
    rw [map_mul]; rfl)

private def prodAutHom {A B Γ : Type*} [Group A] [Group B] [Group Γ]
    (ψA : Γ →* MulAut A) (ψB : Γ →* MulAut B) :
    Γ →* MulAut (A × B) where
  toFun γ := MulEquiv.prodCongr (ψA γ) (ψB γ)
  map_one' := MulEquiv.ext fun ⟨a, b⟩ ↦ Prod.ext
    (by change ψA 1 a = a; rw [map_one]; rfl)
    (by change ψB 1 b = b; rw [map_one]; rfl)
  map_mul' γ₁ γ₂ := MulEquiv.ext fun ⟨a, b⟩ ↦ Prod.ext
    (by change ψA (γ₁ * γ₂) a = ψA γ₁ (ψA γ₂ a); rw [map_mul]; rfl)
    (by change ψB (γ₁ * γ₂) b = ψB γ₁ (ψB γ₂ b); rw [map_mul]; rfl)

private def nestedSemidirectEquivProd {A B Γ : Type*} [Group A] [Group B] [Group Γ]
    (ψA : Γ →* MulAut A) (ψB : Γ →* MulAut B) :
    ((A × B) ⋊[prodAutHom ψA ψB] Γ) ≃*
      (A ⋊[ψA.comp SemidirectProduct.rightHom] (B ⋊[ψB] Γ)) where
  toFun g := ⟨g.left.1, ⟨g.left.2, g.right⟩⟩
  invFun h := ⟨(h.left, h.right.left), h.right.right⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
  map_mul' _ _ := by
    ext
    · rfl
    · rfl
    · rfl

/-! ### 2. Relative quotient subfield extraction over `K` -/

private lemma unramified_of_splits_over_base
    {K L : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ L]
    (hKL : K ≤ L) {B : Finset ℕ}
    (hsplit_B : ∀ (r : ℕ) (hr : r.Prime), r ∈ B →
      let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
      let _ : NumberField K := NumberField.of_module_finite ℚ K
      let _ : NumberField L := NumberField.of_module_finite ℚ L
      ∀ (w' : HeightOneSpectrum (𝓞 L))
        [w'.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal],
        w'.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w'.asIdeal.inertiaDeg (𝓞 K) = 1) :
    ∀ r ∈ B, IsUnramifiedAtPrime K r → IsUnramifiedAtPrime L r := by
  let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  let _ : NumberField L := NumberField.of_module_finite ℚ L
  have _ : IsScalarTower ℤ (𝓞 K) (𝓞 L) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  intro r hrB hKr
  rw [isUnramifiedAtPrime_iff] at hKr ⊢
  by_cases hr : r.Prime
  · intro Q hQ hQ_over
    have _ : Q.IsPrime := hQ
    have _ : Q.LiesOver (Ideal.span {(r : ℤ)}) := hQ_over
    let P : Ideal (𝓞 K) := Q.under (𝓞 K)
    have _ : Q.LiesOver P := ⟨rfl⟩
    have _ : P.IsPrime := hQ.under (𝓞 K)
    have _ : P.LiesOver (Ideal.span {(r : ℤ)}) := ⟨by
      change Ideal.span {(r : ℤ)} = (Q.under (𝓞 K)).under ℤ
      rw [Ideal.under_under]; exact hQ_over.over⟩
    have heK : P.ramificationIdx ℤ = 1 :=
      _root_.Algebra.IsUnramifiedIn.ramificationIdx_eq_one (R := ℤ) hKr ‹_›
    have _ : Q.LiesOver (ratPrimePlace r hr).asIdeal :=
      (liesOver_span_iff_liesOver_ratPrimePlace hr Q).mp hQ_over
    have hQ_ne_bot : Q ≠ ⊥ :=
      Ideal.ne_bot_of_liesOver_of_ne_bot (ratPrimePlace r hr).ne_bot Q
    let w' : HeightOneSpectrum (𝓞 L) := ⟨Q, hQ, hQ_ne_bot⟩
    have he1 : Q.ramificationIdx (𝓞 K) = 1 := (hsplit_B r hr hrB w').1
    have heQ : Q.ramificationIdx ℤ = 1 := by
      rw [Ideal.ramificationIdx_tower (R := ℤ) P Q, heK, he1, one_mul]
    exact Ideal.ramificationIdx_eq_one_iff.mp heQ
  · rcases eq_or_ne r 0 with rfl | hr0
    · simpa using _root_.Algebra.isUnramifiedIn_bot (R := ℤ) (S := 𝓞 L)
    · rcases eq_or_ne r 1 with rfl | _
      · intro P hP hPover
        have hover := hPover.over
        rw [show Ideal.span {((1 : ℕ) : ℤ)} = ⊤ by simp] at hover
        exact absurd hover.symm (hP.under ℤ).ne_top
      · intro P hP hPover
        have hpr : (Ideal.span {(r : ℤ)}).IsPrime := hPover.over ▸ hP.under ℤ
        have hrp : Prime (r : ℤ) :=
          (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hr0)).mp hpr
        exact absurd (Nat.prime_iff_prime_int.mpr hrp) hr

private lemma finrank_semidirect_eq
    {K L : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ K] [IsGalois ℚ K]
    [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (hKL : K ≤ L)
    {P : Type*} [Group P]
    {φ : (K ≃ₐ[ℚ] K) →* MulAut P}
    (e : P ⋊[φ] (K ≃ₐ[ℚ] K) ≃* (L ≃ₐ[ℚ] L)) :
    let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
    Module.finrank K L = Nat.card P := by
  let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Module.Free ℚ K := Module.Free.of_divisionRing ℚ K
  have _ : Module.Free K L := Module.Free.of_divisionRing K L
  let eProd : P ⋊[φ] (K ≃ₐ[ℚ] K) ≃ P × (K ≃ₐ[ℚ] K) :=
    { toFun := fun g ↦ (g.left, g.right)
      invFun := fun g ↦ ⟨g.1, g.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hmul : Module.finrank ℚ K * Module.finrank K L = Module.finrank ℚ L :=
    Module.finrank_mul_finrank ℚ K L
  have hgal_eq : Module.finrank ℚ L = Module.finrank ℚ K * Nat.card P := by
    rw [← IsGalois.card_aut_eq_finrank ℚ L, ← Nat.card_congr e.toEquiv,
      Nat.card_congr eProd, Nat.card_prod, IsGalois.card_aut_eq_finrank ℚ K, mul_comm]
  rw [hgal_eq] at hmul
  exact Nat.mul_left_cancel Module.finrank_pos hmul

private lemma restrictNormalHom_comp_inclusion
    {K L E : IntermediateField ℚ (SeparableClosure ℚ)}
    [Normal ℚ K] [Normal ℚ L]
    (hKL : K ≤ L) (hLE : L ≤ E) (hKE : K ≤ E) (σ : E ≃ₐ[ℚ] E) :
    (IntermediateField.inclusion hKL).restrictNormalHom
        ((IntermediateField.inclusion hLE).restrictNormalHom σ) =
      (IntermediateField.inclusion hKE).restrictNormalHom σ := by
  rw [AlgHom.restrictNormalHom_eq_iff]
  intro x
  have h1 := (IntermediateField.inclusion hKL).restrictNormalHom_commutes
    ((IntermediateField.inclusion hLE).restrictNormalHom σ) x
  have h2 := (IntermediateField.inclusion hLE).restrictNormalHom_commutes σ
    (IntermediateField.inclusion hKL x)
  have h3 := (IntermediateField.inclusion hKE).restrictNormalHom_commutes σ x
  have hinc_eq : IntermediateField.inclusion hLE (IntermediateField.inclusion hKL x) =
      IntermediateField.inclusion hKE x := rfl
  have hinc_rhs : IntermediateField.inclusion hLE
      (IntermediateField.inclusion hKL
        ((IntermediateField.inclusion hKE).restrictNormalHom σ x)) =
      IntermediateField.inclusion hKE
        ((IntermediateField.inclusion hKE).restrictNormalHom σ x) := rfl
  apply (IntermediateField.inclusion hLE).injective
  change IntermediateField.inclusion hLE
      (((IntermediateField.inclusion hLE).restrictNormalHom σ)
        (IntermediateField.inclusion hKL x)) =
    IntermediateField.inclusion hLE
      (IntermediateField.inclusion hKL (((IntermediateField.inclusion hKE).restrictNormalHom σ) x))
  rw [h2, hinc_eq, hinc_rhs, h3]

private lemma restrictNormal_to_inclusion
    {K L : IntermediateField ℚ (SeparableClosure ℚ)} [Normal ℚ K]
    (hKL : K ≤ L) (σ : L ≃ₐ[ℚ] L) :
    let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
    (IntermediateField.inclusion hKL).restrictNormalHom σ = σ.restrictNormal K := by
  let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rw [AlgHom.restrictNormalHom_eq_iff]
  intro x
  exact (σ.restrictNormal_commutes K x).symm

/-- **Relative quotient-preserving Galois subfield extraction over a normal base `K`**:
given `K ≤ E` finite Galois extensions of `ℚ` inside `SeparableClosure ℚ`, an isomorphism
`eE : G ≃* (E ≃ₐ[ℚ] E)`, a homomorphism `projK : G →* (K ≃ₐ[ℚ] K)` matching
`(IntermediateField.inclusion hKE).restrictNormalHom (eE g)`, and a surjective homomorphism
`π : G →* P ⋊[φ] (K ≃ₐ[ℚ] K)` satisfying `(π g).right = projK g`, there exists a finite Galois
subfield `L` with `K ≤ L ≤ E` and an isomorphism `eL : P ⋊[φ] (K ≃ₐ[ℚ] K) ≃* (L ≃ₐ[ℚ] L)`
compatible with `restrictNormal K`, inheriting `IsTotallyReal`, `HasDoubleSylowPlace · p`, and
complete splitting over `K` at all primes where `E / K` splits completely. -/
theorem exists_relative_subfield_of_surjective
    {K E : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ K] [IsGalois ℚ K]
    [FiniteDimensional ℚ E] [IsGalois ℚ E]
    (hKE : K ≤ E)
    {G P : Type*} [Group G] [Group P]
    {φ : (K ≃ₐ[ℚ] K) →* MulAut P}
    (eE : G ≃* (E ≃ₐ[ℚ] E))
    (projK : G →* (K ≃ₐ[ℚ] K))
    (hprojK : ∀ g : G, (IntermediateField.inclusion hKE).restrictNormalHom (eE g) = projK g)
    (π : G →* P ⋊[φ] (K ≃ₐ[ℚ] K))
    (hπ_surj : Function.Surjective π)
    (hπ_right : ∀ g : G, (π g).right = projK g) :
    ∃ (L : IntermediateField ℚ (SeparableClosure ℚ)) (hKL : K ≤ L) (_ : L ≤ E)
      (hfinL : FiniteDimensional ℚ L) (_ : IsGalois ℚ L),
      let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
      let _ : _root_.Algebra K E := (IntermediateField.inclusion hKE).toAlgebra
      let _ : NumberField K := NumberField.of_module_finite ℚ K
      let _ : NumberField E := NumberField.of_module_finite ℚ E
      let _ : NumberField L := @NumberField.of_module_finite ℚ L _ _ _ _ hfinL
      ∃ (eL : P ⋊[φ] (K ≃ₐ[ℚ] K) ≃* (L ≃ₐ[ℚ] L)),
        (∀ (x : P) (σ : K ≃ₐ[ℚ] K),
          (IntermediateField.inclusion hKL).restrictNormalHom (eL ⟨x, σ⟩) = σ) ∧
        (IsTotallyReal E → IsTotallyReal L) ∧
        (∀ p : ℕ, HasDoubleSylowPlace E p → HasDoubleSylowPlace L p) ∧
        (∀ {r : ℕ} (hr : r.Prime),
          (∀ (u : HeightOneSpectrum (𝓞 E)) [u.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal],
            u.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ u.asIdeal.inertiaDeg (𝓞 K) = 1) →
          (∀ (w' : HeightOneSpectrum (𝓞 L)) [w'.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal],
            w'.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w'.asIdeal.inertiaDeg (𝓞 K) = 1)) := by
  obtain ⟨L, hLE, hfd, hgal, eL, heL_int, -, -, hL_real⟩ :=
    exists_subfield_of_surjective eE π hπ_surj
  have _ : FiniteDimensional ℚ L := hfd
  have _ : IsGalois ℚ L := hgal
  have hKL : K ≤ L := by
    let _ : _root_.Algebra L E := (IntermediateField.inclusion hLE).toAlgebra
    have _ : IsScalarTower ℚ L E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : IsGalois L E := IsGalois.tower_top_of_isGalois ℚ L E
    intro y hy
    have hfix : ∀ τ : E ≃ₐ[L] E, τ ⟨y, hKE hy⟩ = ⟨y, hKE hy⟩ := by
      intro τ
      let τQ : E ≃ₐ[ℚ] E := τ.restrictScalars ℚ
      have hresL : (IntermediateField.inclusion hLE).restrictNormalHom τQ = 1 := by
        rw [AlgHom.restrictNormalHom_eq_iff]
        intro z
        exact τ.commutes z
      obtain ⟨g, hg⟩ := eE.surjective τQ
      have hπ1 : π g = 1 := eL.injective <| by
        rw [heL_int g, hg, hresL, map_one]
      have hproj1 : projK g = 1 := by rw [← hπ_right g, hπ1]; rfl
      have hresK : (IntermediateField.inclusion hKE).restrictNormalHom τQ = 1 := by
        rw [← hg, hprojK g, hproj1]
      have hcomm := (IntermediateField.inclusion hKE).restrictNormalHom_commutes τQ ⟨y, hy⟩
      rw [hresK, AlgEquiv.one_apply] at hcomm
      exact hcomm.symm
    obtain ⟨z, hz⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := L) (E := E)
      ⟨y, hKE hy⟩).mpr hfix
    have hz' : z.1 = y := congrArg Subtype.val hz
    exact hz' ▸ z.2
  have heL_res : ∀ (x : P) (σ : K ≃ₐ[ℚ] K),
      (IntermediateField.inclusion hKL).restrictNormalHom (eL ⟨x, σ⟩) = σ := by
    intro x σ
    obtain ⟨g, hg⟩ := hπ_surj ⟨x, σ⟩
    have hright : projK g = σ := (hπ_right g).symm.trans (congrArg SemidirectProduct.right hg)
    rw [← hg, heL_int g, restrictNormalHom_comp_inclusion hKL hLE hKE, hprojK g, hright]
  refine ⟨L, hKL, hLE, hfd, hgal, eL, heL_res, hL_real,
    fun p ↦ hasDoubleSylowPlace_of_le hLE,
    fun {r} hr hsplitE w' hw'_over ↦ ?_⟩
  let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  let _ : _root_.Algebra K E := (IntermediateField.inclusion hKE).toAlgebra
  let _ : _root_.Algebra L E := (IntermediateField.inclusion hLE).toAlgebra
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  let _ : NumberField L := NumberField.of_module_finite ℚ L
  let _ : NumberField E := NumberField.of_module_finite ℚ E
  have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower ℚ L E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (𝓞 ℚ) (𝓞 L) (𝓞 E) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  have _ : IsScalarTower (𝓞 K) (𝓞 L) (𝓞 E) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  obtain ⟨u, hu⟩ := HeightOneSpectrum.under_surjective (𝓞 L) (𝓞 E) w'
  have _ : u.asIdeal.LiesOver w'.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hu.symm⟩
  have _ : u.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal :=
    Ideal.LiesOver.trans u.asIdeal w'.asIdeal (ratPrimePlace r hr).asIdeal
  let wK : HeightOneSpectrum (𝓞 K) := w'.under (𝓞 K)
  have _ : w'.asIdeal.LiesOver wK.asIdeal := ⟨rfl⟩
  have _ : u.asIdeal.LiesOver wK.asIdeal :=
    Ideal.LiesOver.trans u.asIdeal w'.asIdeal wK.asIdeal
  obtain ⟨heE, hfE⟩ := hsplitE u
  have he_mul : u.asIdeal.ramificationIdx (𝓞 K) =
      w'.asIdeal.ramificationIdx (𝓞 K) * u.asIdeal.ramificationIdx (𝓞 L) :=
    Ideal.ramificationIdx_tower (R := 𝓞 K) w'.asIdeal u.asIdeal
  have hf_mul : u.asIdeal.inertiaDeg (𝓞 K) =
      w'.asIdeal.inertiaDeg (𝓞 K) * u.asIdeal.inertiaDeg (𝓞 L) :=
    Ideal.inertiaDeg_tower (R := 𝓞 K) w'.asIdeal u.asIdeal
  rw [heE] at he_mul
  rw [hfE] at hf_mul
  exact ⟨Nat.eq_one_of_mul_eq_one_right he_mul.symm, Nat.eq_one_of_mul_eq_one_right hf_mul.symm⟩

/-! ### 3. Odd-prime metacyclic coprime layer realization -/

/-- **Sylow-place assembly across a prime-power extension**: if `K ≤ L` has `[L : K] = p ^ m` for a
prime `p`, `HasDoubleSylowPlace L p` holds, and `HasDoubleSylowPlaces K` holds, then
`HasDoubleSylowPlaces L` holds. -/
theorem hasDoubleSylowPlaces_of_coprime_pExtension
    {K L : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ L]
    (hKL : K ≤ L) {p : ℕ} (hp : p.Prime)
    (hrel : ∃ m : ℕ,
      (let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
       Module.finrank K L = p ^ m))
    (hLp : HasDoubleSylowPlace L p) (hK_double : HasDoubleSylowPlaces K) :
    HasDoubleSylowPlaces L := by
  let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Module.Free ℚ K := Module.Free.of_divisionRing ℚ K
  have _ : Module.Free K L := Module.Free.of_divisionRing K L
  obtain ⟨m, hm⟩ := hrel
  have hmul : Module.finrank ℚ K * p ^ m = Module.finrank ℚ L := by
    rw [← hm]; exact Module.finrank_mul_finrank ℚ K L
  rw [hasDoubleSylowPlaces_iff]
  intro q hq hq_dvd
  by_cases hqp : q = p
  · exact hqp ▸ hLp
  · have hqK_dvd : q ∣ Module.finrank ℚ K := by
      rw [← hmul] at hq_dvd
      rcases hq.dvd_mul.mp hq_dvd with hqK | hqm
      · exact hqK
      · exact absurd ((hp.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hqm)).resolve_left hq.ne_one)
          hqp
    have hfac : (Module.finrank ℚ K).factorization q = (Module.finrank ℚ L).factorization q := by
      have hK0 : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
      have hpm0 : p ^ m ≠ 0 := pow_ne_zero m hp.ne_zero
      rw [← hmul, Nat.factorization_mul hK0 hpm0, Finsupp.add_apply, hp.factorization_pow,
        Finsupp.single_apply, ite_eq_right_iff.mpr fun hpq ↦ absurd hpq.symm hqp, add_zero]
    exact hasDoubleSylowPlace_of_le_of_factorization_eq hKL
      ((hasDoubleSylowPlaces_iff K).mp hK_double q hq hqK_dvd) hfac

private lemma hasDoubleSylowPlace_of_split_cyclic_coprime
    {K L : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ L]
    (hKL : K ≤ L) {p m : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime (Module.finrank ℚ K) p)
    (hdeg_KL :
      let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
      Module.finrank K L = p ^ m)
    {q₁ q₂ : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq_ne : q₁ ≠ q₂)
    (hdeg_q₁ :
      let _ : NumberField L := NumberField.of_module_finite ℚ L
      ∀ (w' : HeightOneSpectrum (𝓞 L)) [w'.asIdeal.LiesOver (ratPrimePlace q₁ hq₁).asIdeal],
        Module.finrank ((ratPrimePlace q₁ hq₁).adicCompletion ℚ) (w'.adicCompletion L) = p ^ m)
    (hdeg_q₂ :
      let _ : NumberField L := NumberField.of_module_finite ℚ L
      ∀ (w' : HeightOneSpectrum (𝓞 L)) [w'.asIdeal.LiesOver (ratPrimePlace q₂ hq₂).asIdeal],
        Module.finrank ((ratPrimePlace q₂ hq₂).adicCompletion ℚ) (w'.adicCompletion L) = p ^ m) :
    HasDoubleSylowPlace L p := by
  rw [hasDoubleSylowPlace_iff]
  let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Module.Free ℚ K := Module.Free.of_divisionRing ℚ K
  have _ : Module.Free K L := Module.Free.of_divisionRing K L
  let _ : NumberField L := NumberField.of_module_finite ℚ L
  have hmul : Module.finrank ℚ K * p ^ m = Module.finrank ℚ L := by
    rw [← hdeg_KL]; exact Module.finrank_mul_finrank ℚ K L
  have hK0 : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have hpm0 : p ^ m ≠ 0 := pow_ne_zero m hp.ne_zero
  have hfacK : (Module.finrank ℚ K).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd ↦
      hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hd dvd_rfl)
  have hfacL : (Module.finrank ℚ L).factorization p = m := by
    rw [← hmul, Nat.factorization_mul hK0 hpm0, Finsupp.add_apply, hfacK, zero_add,
      hp.factorization_pow, Finsupp.single_eq_same]
  refine ⟨ratPrimePlace q₁ hq₁, ratPrimePlace q₂ hq₂,
    fun h ↦ hq_ne (by
      have hg := congrArg Rat.HeightOneSpectrum.natGenerator h
      rwa [natGenerator_ratPrimePlace, natGenerator_ratPrimePlace] at hg),
    fun w₁ _ ↦ ?_, fun w₂ _ ↦ ?_⟩
  · rw [hfacL, hdeg_q₁ w₁]
  · rw [hfacL, hdeg_q₂ w₂]

private lemma splitsCompletely_trans_tower
    {K F L : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ F] [FiniteDimensional ℚ L]
    (hKF : K ≤ F) (hFL : F ≤ L) {r : ℕ} (hr : r.Prime)
    (hsplit_KF :
      let _ : _root_.Algebra K F := (IntermediateField.inclusion hKF).toAlgebra
      let _ : NumberField K := NumberField.of_module_finite ℚ K
      let _ : NumberField F := NumberField.of_module_finite ℚ F
      ∀ (u : HeightOneSpectrum (𝓞 F)) [u.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal],
        u.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ u.asIdeal.inertiaDeg (𝓞 K) = 1)
    (hsplit_FL :
      let _ : _root_.Algebra F L := (IntermediateField.inclusion hFL).toAlgebra
      let _ : NumberField F := NumberField.of_module_finite ℚ F
      let _ : NumberField L := NumberField.of_module_finite ℚ L
      ∀ (w' : HeightOneSpectrum (𝓞 L)) [w'.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal],
        w'.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ w'.asIdeal.inertiaDeg (𝓞 F) = 1) :
    let _ : _root_.Algebra K L := (IntermediateField.inclusion (hKF.trans hFL)).toAlgebra
    let _ : NumberField K := NumberField.of_module_finite ℚ K
    let _ : NumberField L := NumberField.of_module_finite ℚ L
    ∀ (w' : HeightOneSpectrum (𝓞 L)) [w'.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal],
      w'.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w'.asIdeal.inertiaDeg (𝓞 K) = 1 := by
  intro _ _ _ w' hw'_over
  let _ : _root_.Algebra K F := (IntermediateField.inclusion hKF).toAlgebra
  let _ : _root_.Algebra F L := (IntermediateField.inclusion hFL).toAlgebra
  let _ : NumberField F := NumberField.of_module_finite ℚ F
  have _ : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (𝓞 ℚ) (𝓞 F) (𝓞 L) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  have _ : IsScalarTower (𝓞 K) (𝓞 F) (𝓞 L) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  let u : HeightOneSpectrum (𝓞 F) := w'.under (𝓞 F)
  have _ : w'.asIdeal.LiesOver u.asIdeal := ⟨rfl⟩
  have _ : u.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal :=
    ⟨by
      change (ratPrimePlace r hr).asIdeal = (w'.asIdeal.under (𝓞 F)).under (𝓞 ℚ)
      rw [Ideal.under_under]
      exact hw'_over.over⟩
  obtain ⟨heKF, hfKF⟩ := hsplit_KF u
  obtain ⟨heFL, hfFL⟩ := hsplit_FL w'
  refine ⟨?_, ?_⟩
  · rw [Ideal.ramificationIdx_tower (R := 𝓞 K) u.asIdeal w'.asIdeal, heKF, heFL, mul_one]
  · rw [Ideal.inertiaDeg_tower (R := 𝓞 K) u.asIdeal w'.asIdeal, hfKF, hfFL, mul_one]

private lemma splitsCompletely_sup_left
    {K F : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ K] [IsGalois ℚ K]
    [FiniteDimensional ℚ F] [IsGalois ℚ F]
    {r : ℕ} (hr : r.Prime)
    (hsplit_F :
      let _ : NumberField F := NumberField.of_module_finite ℚ F
      ∀ (u : HeightOneSpectrum (𝓞 F)) [u.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal],
        u.asIdeal.ramificationIdx ℤ = 1 ∧ u.asIdeal.inertiaDeg ℤ = 1) :
    let E := K ⊔ F
    let _ : _root_.Algebra K E := (IntermediateField.inclusion (le_sup_left : K ≤ E)).toAlgebra
    let _ : NumberField K := NumberField.of_module_finite ℚ K
    let _ : NumberField E :=
      @NumberField.of_module_finite ℚ E _ _ _ _ (finiteDimensional_sup K F)
    ∀ (w' : HeightOneSpectrum (𝓞 E)) [w'.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal],
      w'.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w'.asIdeal.inertiaDeg (𝓞 K) = 1 := by
  intro E _ _ _ w' hw'_over
  have _ : FiniteDimensional ℚ E := finiteDimensional_sup K F
  have _ : IsGalois ℚ E := isGalois_sup K F
  let _ : _root_.Algebra F E := (IntermediateField.inclusion (le_sup_right : F ≤ E)).toAlgebra
  let _ : NumberField F := NumberField.of_module_finite ℚ F
  have _ : IsScalarTower ℚ K E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsGalois K E := IsGalois.tower_top_of_isGalois ℚ K E
  have _ : IsScalarTower (𝓞 ℚ) (𝓞 K) (𝓞 E) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  have _ : IsScalarTower (𝓞 ℚ) (𝓞 F) (𝓞 E) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  let wK : HeightOneSpectrum (𝓞 K) := w'.under (𝓞 K)
  have _ : w'.asIdeal.LiesOver wK.asIdeal := ⟨rfl⟩
  let uF : HeightOneSpectrum (𝓞 F) := w'.under (𝓞 F)
  have _ : w'.asIdeal.LiesOver uF.asIdeal := ⟨rfl⟩
  have _ : uF.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal :=
    ⟨by
      change (ratPrimePlace r hr).asIdeal = (w'.asIdeal.under (𝓞 F)).under (𝓞 ℚ)
      rw [Ideal.under_under]
      exact hw'_over.over⟩
  obtain ⟨heF, hfF⟩ := hsplit_F uF
  have heF_Q : uF.asIdeal.ramificationIdx (𝓞 ℚ) = 1 :=
    (Ideal.ramificationIdx_ringOfIntegers_rat_eq_int uF.asIdeal).trans heF
  have hfF_Q : uF.asIdeal.inertiaDeg (𝓞 ℚ) = 1 :=
    (Ideal.inertiaDeg_ringOfIntegers_rat_eq_int uF.asIdeal).trans hfF
  have hstab_F : MulAction.stabilizer (F ≃ₐ[ℚ] F) uF.asIdeal = ⊥ := by
    refine Subgroup.card_eq_one.mp ?_
    rw [Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 ℚ) uF.asIdeal,
      heF_Q, hfF_Q, mul_one]
  have hstab_KE : MulAction.stabilizer (E ≃ₐ[K] E) w'.asIdeal = ⊥ := by
    rw [eq_bot_iff]
    rintro τ hτ
    rw [Subgroup.mem_bot]
    let τQ : E ≃ₐ[ℚ] E := τ.restrictScalars ℚ
    have hresK : (IntermediateField.inclusion (le_sup_left : K ≤ E)).restrictNormalHom τQ = 1 := by
      rw [AlgHom.restrictNormalHom_eq_iff]
      intro x
      exact τ.commutes x
    let σF : F ≃ₐ[ℚ] F :=
      (IntermediateField.inclusion (le_sup_right : F ≤ E)).restrictNormalHom τQ
    have hσF_stab : σF ∈ MulAction.stabilizer (F ≃ₐ[ℚ] F) uF.asIdeal := by
      rw [MulAction.mem_stabilizer_iff]
      apply Ideal.ext
      intro a
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      change (σF⁻¹ • a : 𝓞 F) ∈ w'.asIdeal.under (𝓞 F) ↔ a ∈ w'.asIdeal.under (𝓞 F)
      rw [Ideal.mem_comap, Ideal.mem_comap]
      have hcomm_inv : (algebraMap (𝓞 F) (𝓞 E) (σF⁻¹ • a) : E) =
          τQ⁻¹ (algebraMap (𝓞 F) (𝓞 E) a : E) := by
        have hmap : σF⁻¹ =
            (IntermediateField.inclusion (le_sup_right : F ≤ E)).restrictNormalHom τQ⁻¹ :=
          (map_inv ((IntermediateField.inclusion (le_sup_right : F ≤ E)).restrictNormalHom)
            τQ).symm
        rw [hmap]
        exact (IntermediateField.inclusion (le_sup_right : F ≤ E)).restrictNormalHom_commutes
          τQ⁻¹ (a : F)
      have hring_inv : algebraMap (𝓞 F) (𝓞 E) (σF⁻¹ • a) =
          τQ⁻¹ • algebraMap (𝓞 F) (𝓞 E) a := NumberField.RingOfIntegers.ext hcomm_inv
      rw [hring_inv]
      have hτQ_stab : w'.asIdeal = τQ • w'.asIdeal := by
        change w'.asIdeal = τ • w'.asIdeal
        exact (MulAction.mem_stabilizer_iff.mp hτ).symm
      rw [← Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← hτQ_stab]
    rw [hstab_F, Subgroup.mem_bot] at hσF_stab
    let E_fix : IntermediateField ℚ (SeparableClosure ℚ) :=
      { carrier := { x : SeparableClosure ℚ | ∃ hx : x ∈ E, τQ ⟨x, hx⟩ = ⟨x, hx⟩ }
        add_mem' := by
          rintro x y ⟨hx, hx_eq⟩ ⟨hy, hy_eq⟩
          refine ⟨E.add_mem hx hy, ?_⟩
          change τQ (⟨x, hx⟩ + ⟨y, hy⟩) = ⟨x, hx⟩ + ⟨y, hy⟩
          rw [map_add, hx_eq, hy_eq]
        zero_mem' := ⟨E.zero_mem, map_zero τQ⟩
        mul_mem' := by
          rintro x y ⟨hx, hx_eq⟩ ⟨hy, hy_eq⟩
          refine ⟨E.mul_mem hx hy, ?_⟩
          change τQ (⟨x, hx⟩ * ⟨y, hy⟩) = ⟨x, hx⟩ * ⟨y, hy⟩
          rw [map_mul, hx_eq, hy_eq]
        one_mem' := ⟨E.one_mem, map_one τQ⟩
        inv_mem' := by
          rintro x ⟨hx, hx_eq⟩
          refine ⟨E.inv_mem hx, ?_⟩
          change τQ (⟨x, hx⟩⁻¹) = ⟨x, hx⟩⁻¹
          rw [map_inv₀, hx_eq]
        algebraMap_mem' := fun q ↦ ⟨E.algebraMap_mem q, τQ.commutes q⟩ }
    have hK_le_fix : K ≤ E_fix := fun x hx ↦ ⟨(le_sup_left : K ≤ E) hx, by
      have hc := (IntermediateField.inclusion (le_sup_left : K ≤ E)).restrictNormalHom_commutes
        τQ ⟨x, hx⟩
      rw [hresK, AlgEquiv.one_apply] at hc
      exact hc.symm⟩
    have hF_le_fix : F ≤ E_fix := fun x hx ↦ ⟨(le_sup_right : F ≤ E) hx, by
      have hc := (IntermediateField.inclusion (le_sup_right : F ≤ E)).restrictNormalHom_commutes
        τQ ⟨x, hx⟩
      change (IntermediateField.inclusion (le_sup_right : F ≤ E)) (σF ⟨x, hx⟩) =
        τQ ⟨x, (le_sup_right : F ≤ E) hx⟩ at hc
      rw [hσF_stab, AlgEquiv.one_apply] at hc
      exact hc.symm⟩
    have hE_le_fix : E ≤ E_fix := sup_le hK_le_fix hF_le_fix
    apply AlgEquiv.ext
    intro x
    obtain ⟨_, hx_eq⟩ := hE_le_fix x.2
    exact hx_eq
  have hcard_stab : Nat.card (MulAction.stabilizer (E ≃ₐ[K] E) w'.asIdeal) = 1 := by
    rw [hstab_KE, Subgroup.card_bot]
  rw [Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 K) w'.asIdeal] at hcard_stab
  exact ⟨Nat.eq_one_of_mul_eq_one_right hcard_stab, Nat.eq_one_of_mul_eq_one_left hcard_stab⟩

private lemma realize_odd_case3_invariant_prod
    {p : ℕ} (hp : p.Prime)
    {P : Type} [Group P] [Finite P] [IsMulCommutative P] (hP : IsPGroup p P)
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (hK_real : IsTotallyReal K) (hcop : Nat.Coprime (Module.finrank ℚ K) p)
    (hK_unr_p : IsUnramifiedAtPrime K p)
    (φ : (K ≃ₐ[ℚ] K) →* MulAut P) (B : Finset ℕ)
    (A B_sub : Subgroup P) [hA_cyc : IsCyclic A] [hB_cyc : IsCyclic B_sub]
    (hA_inv : ∀ γ : K ≃ₐ[ℚ] K, A.map (φ γ).toMonoidHom = A)
    (hB_inv : ∀ γ : K ≃ₐ[ℚ] K, B_sub.map (φ γ).toMonoidHom = B_sub)
    (hAB_inf : A ⊓ B_sub = ⊥) (hAB_sup : A ⊔ B_sub = ⊤) :
    ∃ (L : IntermediateField ℚ (SeparableClosure ℚ)) (hKL : K ≤ L)
      (hfinL : FiniteDimensional ℚ L) (_ : IsGalois ℚ L)
      (e : P ⋊[φ] (K ≃ₐ[ℚ] K) ≃* (L ≃ₐ[ℚ] L)),
      IsTotallyReal L ∧
      (∀ (x : P) (σ : K ≃ₐ[ℚ] K),
        (IntermediateField.inclusion hKL).restrictNormalHom (e ⟨x, σ⟩) = σ) ∧
      (let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
       let _ : NumberField K := NumberField.of_module_finite ℚ K
       let _ : NumberField L := @NumberField.of_module_finite ℚ L _ _ _ _ hfinL
       ∀ (r : ℕ) (hr : r.Prime), r ∈ B →
         ∀ (w' : HeightOneSpectrum (𝓞 L)) [w'.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal],
           w'.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w'.asIdeal.inertiaDeg (𝓞 K) = 1) ∧
      (∀ r ∈ B, IsUnramifiedAtPrime K r → IsUnramifiedAtPrime L r) ∧
      HasDoubleSylowPlace L p ∧
      (HasDoubleSylowPlaces K → HasDoubleSylowPlaces L) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hcommP : ∀ x y : P, x * y = y * x := IsMulCommutative.is_comm.comm
  have _ : IsMulCommutative A := ⟨⟨fun a b ↦ Subtype.ext (hcommP a.1 b.1)⟩⟩
  let φA : (K ≃ₐ[ℚ] K) →* MulAut A := subgroupInvariantAut φ A hA_inv
  let φB : (K ≃ₐ[ℚ] K) →* MulAut B_sub := subgroupInvariantAut φ B_sub hB_inv
  let mulAB : A × B_sub →* P :=
    A.subtype.noncommCoprod B_sub.subtype fun a b ↦ hcommP a.1 b.1
  let eAB : A × B_sub ≃* P :=
    MulEquiv.ofBijective mulAB <| by
      have hinj : Function.Injective mulAB := by
        rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
        rintro ⟨a, b⟩ hab
        have hab' : (a : P) = (b : P)⁻¹ := eq_inv_of_mul_eq_one_left hab
        have ha_mem : (a : P) ∈ A ⊓ B_sub := ⟨a.2, hab' ▸ (b⁻¹).2⟩
        rw [hAB_inf, Subgroup.mem_bot] at ha_mem
        have ha1 : a = 1 := Subtype.ext ha_mem
        have hb1 : b = 1 := Subtype.ext (inv_eq_one.mp (hab'.symm.trans ha_mem))
        exact Prod.ext ha1 hb1
      have hsurj : Function.Surjective mulAB := by
        intro x
        have hnormA : A.Normal := ⟨fun u hu g ↦ by rw [hcommP g u, mul_inv_cancel_right]; exact hu⟩
        have hx : x ∈ ((A ⊔ B_sub : Subgroup P) : Set P) := by rw [hAB_sup]; trivial
        rw [Subgroup.normal_mul] at hx
        obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
      exact ⟨hinj, hsurj⟩
  have heAB_equiv : ∀ (σ : K ≃ₐ[ℚ] K) (z : A × B_sub),
      eAB (prodAutHom φA φB σ z) = φ σ (eAB z) := fun σ ⟨a, b⟩ ↦ by
    change (φ σ a.1) * (φ σ b.1) = φ σ (a.1 * b.1)
    exact (map_mul (φ σ) a.1 b.1).symm
  let eP_prod : P ⋊[φ] (K ≃ₐ[ℚ] K) ≃*
      A ⋊[φA.comp SemidirectProduct.rightHom] (B_sub ⋊[φB] (K ≃ₐ[ℚ] K)) :=
    (semidirectCongrLeft eAB.symm fun σ x ↦ by
      apply eAB.injective
      rw [eAB.apply_symm_apply, heAB_equiv, eAB.apply_symm_apply]).trans
      (nestedSemidirectEquivProd φA φB)
  obtain ⟨mA, hmA⟩ := IsPGroup.iff_card.mp (hP.to_subgroup A)
  obtain ⟨mB, hmB⟩ := IsPGroup.iff_card.mp (hP.to_subgroup B_sub)
  have _ : NeZero (p ^ mA) := ⟨(pow_pos hp.pos mA).ne'⟩
  have _ : NeZero (p ^ mB) := ⟨(pow_pos hp.pos mB).ne'⟩
  obtain ⟨eA⟩ := nonempty_zmodMulEquiv_of_isCyclic hmA
  obtain ⟨eB⟩ := nonempty_zmodMulEquiv_of_isCyclic hmB
  let ψB : (K ≃ₐ[ℚ] K) →* MulAut (Multiplicative (ZMod (p ^ mB))) :=
    ((MulAut.congr eB.symm).toMonoidHom).comp φB
  have h1 := exists_split_cyclic_primePow_over_base K hK_real hp mB hK_unr_p ψB 1 (insert p B)
  rcases h1 with ⟨K₁, hKK₁, hfinK₁, hgalK₁, eK₁₀, _, _, _, _, _, _, _, hdeg_KK₁, hK₁_real,
    heK₁₀_res, hsplit_K₁B, hunr_K₁B, _, _⟩
  have _ : FiniteDimensional ℚ K₁ := hfinK₁
  have _ : IsGalois ℚ K₁ := hgalK₁
  let _ : _root_.Algebra K K₁ := (IntermediateField.inclusion hKK₁).toAlgebra
  have _ : IsScalarTower ℚ K K₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Module.Free ℚ K := Module.Free.of_divisionRing ℚ K
  have _ : Module.Free K K₁ := Module.Free.of_divisionRing K K₁
  have hK₁_unr_p : IsUnramifiedAtPrime K₁ p :=
    hunr_K₁B p (Finset.mem_insert_self p B) hK_unr_p
  let eK₁ : B_sub ⋊[φB] (K ≃ₐ[ℚ] K) ≃* (K₁ ≃ₐ[ℚ] K₁) :=
    (semidirectCongrLeft eB.symm fun σ x ↦ by simp [ψB]).trans eK₁₀
  have heK₁_res : ∀ (b : B_sub) (σ : K ≃ₐ[ℚ] K),
      (IntermediateField.inclusion hKK₁).restrictNormalHom (eK₁ ⟨b, σ⟩) = σ := fun b σ ↦ by
    rw [restrictNormal_to_inclusion hKK₁]
    exact heK₁₀_res (eB.symm b) σ
  obtain ⟨gB, hgB_gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hB_cyc
  have hord_gB : orderOf gB = p ^ mB := by
    rw [← Nat.card_zpowers, hgB_gen, Subgroup.card_top, hmB]
  let σ₀ : K₁ ≃ₐ[ℚ] K₁ := eK₁ ⟨gB, 1⟩
  have hord_σ₀ : orderOf σ₀ = p ^ mB := by
    have hord_inl : orderOf (⟨gB, 1⟩ : B_sub ⋊[φB] (K ≃ₐ[ℚ] K)) = orderOf gB := by
      change orderOf (SemidirectProduct.inl gB : B_sub ⋊[φB] (K ≃ₐ[ℚ] K)) = orderOf gB
      exact orderOf_injective (SemidirectProduct.inl : B_sub →* _)
        SemidirectProduct.inl_injective gB
    rw [eK₁.orderOf_eq, hord_inl, hord_gB]
  let resK₁ : (K₁ ≃ₐ[ℚ] K₁) →* (K ≃ₐ[ℚ] K) := (IntermediateField.inclusion hKK₁).restrictNormalHom
  let ψA : (K₁ ≃ₐ[ℚ] K₁) →* MulAut (Multiplicative (ZMod (p ^ mA))) :=
    (((MulAut.congr eA.symm).toMonoidHom).comp φA).comp resK₁
  have h2 := exists_split_cyclic_primePow_over_base K₁ hK₁_real hp mA hK₁_unr_p ψA σ₀ B
  rcases h2 with ⟨L, hK₁L, hfinL, hgalL, eL₀, q₁, q₂, hq₁, hq₂, hq_ne, _, _, hdeg_K₁L, hL_real,
    heL₀_res, hsplit_K₁L_B, _, hdeg_Lq₁, hdeg_Lq₂⟩
  have _ : FiniteDimensional ℚ L := hfinL
  have _ : IsGalois ℚ L := hgalL
  let _ : _root_.Algebra K₁ L := (IntermediateField.inclusion hK₁L).toAlgebra
  let hKL : K ≤ L := hKK₁.trans hK₁L
  let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  have _ : IsScalarTower ℚ K₁ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K K₁ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Module.Free K₁ L := Module.Free.of_divisionRing K₁ L
  have _ : Module.Free K L := Module.Free.of_divisionRing K L
  let eA_semi : A ⋊[φA.comp SemidirectProduct.rightHom] (B_sub ⋊[φB] (K ≃ₐ[ℚ] K)) ≃*
      Multiplicative (ZMod (p ^ mA)) ⋊[ψA] (K₁ ≃ₐ[ℚ] K₁) :=
    SemidirectProduct.congr eA.symm eK₁ fun g ↦ by
      ext z
      have hright : resK₁ (eK₁ g) = g.right := by
        obtain ⟨b, σ⟩ := g
        exact heK₁_res b σ
      change eA.symm (φA g.right z) = eA.symm (φA (resK₁ (eK₁ g)) (eA (eA.symm z)))
      rw [eA.apply_symm_apply, hright]
  let e : P ⋊[φ] (K ≃ₐ[ℚ] K) ≃* (L ≃ₐ[ℚ] L) := (eP_prod.trans eA_semi).trans eL₀
  have he_res : ∀ (x : P) (σ : K ≃ₐ[ℚ] K),
      (IntermediateField.inclusion hKL).restrictNormalHom (e ⟨x, σ⟩) = σ := fun x σ ↦ by
    rw [← restrictNormalHom_comp_inclusion hKK₁ hK₁L hKL]
    have hL_step : (IntermediateField.inclusion hK₁L).restrictNormalHom (e ⟨x, σ⟩) =
        eK₁ ⟨(eAB.symm x).2, σ⟩ := by
      rw [restrictNormal_to_inclusion hK₁L]
      exact heL₀_res (eA.symm (eAB.symm x).1) (eK₁ ⟨(eAB.symm x).2, σ⟩)
    rw [hL_step, heK₁_res]
  have hsplit_L_B :
      let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
      let _ : NumberField K := NumberField.of_module_finite ℚ K
      let _ : NumberField L := @NumberField.of_module_finite ℚ L _ _ _ _ hfinL
      ∀ (r : ℕ) (hr : r.Prime), r ∈ B →
        ∀ (w' : HeightOneSpectrum (𝓞 L)) [w'.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal],
          w'.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w'.asIdeal.inertiaDeg (𝓞 K) = 1 :=
    fun r hr hrB w' _ ↦
      splitsCompletely_trans_tower hKK₁ hK₁L hr
        (fun u _ ↦ hsplit_K₁B r hr (Finset.mem_insert_of_mem hrB) u)
        (fun w'' _ ↦ hsplit_K₁L_B r hr hrB w'') w'
  have hdeg_KL :
      let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
      Module.finrank K L = p ^ (mA + mB) := by
    have hcardP : Nat.card P = p ^ (mA + mB) := by
      rw [Nat.card_congr eAB.symm.toEquiv, Nat.card_prod, hmA, hmB, ← pow_add]
    exact (finrank_semidirect_eq hKL e).trans hcardP
  have hLp : HasDoubleSylowPlace L p :=
    hasDoubleSylowPlace_of_split_cyclic_coprime hKL hp hcop hdeg_KL hq₁ hq₂ hq_ne
      (fun w₁ _ ↦ by rw [hdeg_Lq₁ w₁, hord_σ₀, ← pow_add])
      (fun w₂ _ ↦ by rw [hdeg_Lq₂ w₂, hord_σ₀, ← pow_add])
  exact ⟨L, hKL, hfinL, hgalL, e, hL_real, he_res, hsplit_L_B,
    unramified_of_splits_over_base hKL hsplit_L_B, hLp,
    hasDoubleSylowPlaces_of_coprime_pExtension hKL hp ⟨mA + mB, hdeg_KL⟩ hLp⟩

private lemma exists_cyclic_compositum_base_for_case4
    {p : ℕ} (hp : p.Prime)
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (hK_real : IsTotallyReal K) (hcop : Nat.Coprime (Module.finrank ℚ K) p)
    (hK_unr_p : IsUnramifiedAtPrime K p)
    (N : ℕ) (B : Finset ℕ) :
    have _ : NeZero (p ^ N) := ⟨(pow_pos hp.pos N).ne'⟩
    ∃ (K₁ : IntermediateField ℚ (SeparableClosure ℚ)) (hKK₁ : K ≤ K₁)
      (hfinK₁ : FiniteDimensional ℚ K₁) (_ : IsGalois ℚ K₁)
      (eK₁ : (Multiplicative (ZMod (p ^ N)) × (K ≃ₐ[ℚ] K)) ≃* (K₁ ≃ₐ[ℚ] K₁))
      (σ₀ : K₁ ≃ₐ[ℚ] K₁),
      IsTotallyReal K₁ ∧
      IsUnramifiedAtPrime K₁ p ∧
      Module.finrank ℚ K₁ = Module.finrank ℚ K * p ^ N ∧
      orderOf σ₀ = p ^ N ∧
      (∀ (y : Multiplicative (ZMod (p ^ N))) (σ : K ≃ₐ[ℚ] K),
        (IntermediateField.inclusion hKK₁).restrictNormalHom (eK₁ (y, σ)) = σ) ∧
      (let _ : _root_.Algebra K K₁ := (IntermediateField.inclusion hKK₁).toAlgebra
       let _ : NumberField K := NumberField.of_module_finite ℚ K
       let _ : NumberField K₁ := @NumberField.of_module_finite ℚ K₁ _ _ _ _ hfinK₁
       ∀ (r : ℕ) (hr : r.Prime), r ∈ B →
         ∀ (v : HeightOneSpectrum (𝓞 K₁)) [v.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal],
           v.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ v.asIdeal.inertiaDeg (𝓞 K) = 1) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero (p ^ N) := ⟨(pow_pos hp.pos N).ne'⟩
  let Qbot : IntermediateField ℚ (SeparableClosure ℚ) := ⊥
  have _ : FiniteDimensional ℚ Qbot := inferInstance
  have _ : IsGalois ℚ Qbot := inferInstance
  have hQbot_fin1 : Module.finrank ℚ Qbot = 1 := IntermediateField.finrank_bot
  have hQbot_real : IsTotallyReal Qbot :=
    (isTotallyReal_iff_numberField Qbot).mpr inferInstance
  have hp_primeZ : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  have hQbot_unr_p : IsUnramifiedAtPrime Qbot p := by
    refine (isUnramifiedAtPrime_iff Qbot p).mpr ?_
    let _ : NumberField Qbot := NumberField.of_module_finite ℚ Qbot
    intro P hP hPover
    have _ : P.IsPrime := hP
    have _ : P.LiesOver (Ideal.span {(p : ℤ)}) := hPover
    have hle := TauCeti.RamificationInertia.ramificationIdx_le_finrank ℤ P
    rw [NumberField.RingOfIntegers.rank Qbot, hQbot_fin1] at hle
    exact (Ideal.ramificationIdx_eq_one_iff (R := ℤ) (q := P)).mp
      (le_antisymm hle (P.ramificationIdx_pos ℤ))
  have hF₀_step :=
    exists_split_cyclic_primePow_over_base Qbot hQbot_real hp N hQbot_unr_p 1 1
      (insert p B)
  rcases hF₀_step with ⟨F₀, hbotF₀, hfinF₀, hgalF₀, eF₀_semi, _, _, _, _, _, _, _, hdeg_F₀_rel,
    hF₀_real, _, hsplit_F₀_B, _, _, _⟩
  have _ : FiniteDimensional ℚ F₀ := hfinF₀
  have _ : IsGalois ℚ F₀ := hgalF₀
  let _ : _root_.Algebra Qbot F₀ := (IntermediateField.inclusion hbotF₀).toAlgebra
  have _ : IsScalarTower ℚ Qbot F₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Module.Free ℚ Qbot := Module.Free.of_divisionRing ℚ Qbot
  have _ : Module.Free Qbot F₀ := Module.Free.of_divisionRing Qbot F₀
  have hdeg_F₀ : Module.finrank ℚ F₀ = p ^ N := by
    have hm := Module.finrank_mul_finrank ℚ Qbot F₀
    rw [hQbot_fin1, one_mul] at hm
    exact hm.symm.trans hdeg_F₀_rel
  have htriv_bot : ∀ σ : Qbot ≃ₐ[ℚ] Qbot, σ = 1 := fun σ ↦ by
    have hcard1 : Nat.card (Qbot ≃ₐ[ℚ] Qbot) = 1 := by
      rw [IsGalois.card_aut_eq_finrank ℚ Qbot, hQbot_fin1]
    have hsub : Subsingleton (Qbot ≃ₐ[ℚ] Qbot) := (Nat.card_eq_one_iff_unique.mp hcard1).1
    exact Subsingleton.elim σ 1
  let eF₀_z : Multiplicative (ZMod (p ^ N)) ≃* (F₀ ≃ₐ[ℚ] F₀) :=
    { toFun := fun z ↦ eF₀_semi ⟨z, 1⟩
      invFun := fun σ ↦ (eF₀_semi.symm σ).left
      left_inv := fun z ↦ by simp
      right_inv := fun σ ↦ by
        apply eF₀_semi.symm.injective
        rw [eF₀_semi.symm_apply_apply]
        exact SemidirectProduct.ext rfl (htriv_bot _).symm
      map_mul' := fun z₁ z₂ ↦ by
        rw [← map_mul eF₀_semi]
        exact congrArg eF₀_semi (SemidirectProduct.ext (by simp) (mul_one 1).symm) }
  have hsplit_F₀_Z : ∀ (r : ℕ) (hr : r.Prime), r ∈ insert p B →
      let _ : NumberField F₀ := NumberField.of_module_finite ℚ F₀
      ∀ (u : HeightOneSpectrum (𝓞 F₀)) [u.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal],
        u.asIdeal.ramificationIdx ℤ = 1 ∧ u.asIdeal.inertiaDeg ℤ = 1 := by
    intro r hr hrB _ u hu_over
    let _ : NumberField Qbot := NumberField.of_module_finite ℚ Qbot
    have _ : IsScalarTower ℤ (𝓞 Qbot) (𝓞 F₀) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
    let ubot : Ideal (𝓞 Qbot) := u.asIdeal.under (𝓞 Qbot)
    have _ : u.asIdeal.LiesOver ubot := ⟨rfl⟩
    have _ : ubot.IsPrime := u.isPrime.under (𝓞 Qbot)
    have hprod_le : ubot.ramificationIdx ℤ * ubot.inertiaDeg ℤ ≤ 1 := by
      have hle := TauCeti.RamificationInertia.ramificationIdx_mul_inertiaDeg_le_finrank ℤ ubot
      rwa [NumberField.RingOfIntegers.rank Qbot, hQbot_fin1] at hle
    have hprod_pos : 1 ≤ ubot.ramificationIdx ℤ * ubot.inertiaDeg ℤ :=
      Nat.mul_pos (ubot.ramificationIdx_pos ℤ) (ubot.inertiaDeg_pos ℤ)
    have hprod_eq1 : ubot.ramificationIdx ℤ * ubot.inertiaDeg ℤ = 1 :=
      le_antisymm hprod_le hprod_pos
    have he_bot : ubot.ramificationIdx ℤ = 1 := Nat.eq_one_of_mul_eq_one_right hprod_eq1
    have hf_bot : ubot.inertiaDeg ℤ = 1 := Nat.eq_one_of_mul_eq_one_left hprod_eq1
    obtain ⟨he_rel, hf_rel⟩ := hsplit_F₀_B r hr hrB u
    refine ⟨?_, ?_⟩
    · rw [Ideal.ramificationIdx_tower (R := ℤ) ubot u.asIdeal, he_bot, he_rel, one_mul]
    · rw [Ideal.inertiaDeg_tower (R := ℤ) ubot u.asIdeal, hf_bot, hf_rel, one_mul]
  have hF₀_unr_p : IsUnramifiedAtPrime F₀ p := by
    refine (isUnramifiedAtPrime_iff F₀ p).mpr ?_
    let _ : NumberField F₀ := NumberField.of_module_finite ℚ F₀
    intro Q hQ hQover
    have _ : Q.IsPrime := hQ
    have _ : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQover
    have _ : Q.LiesOver (ratPrimePlace p hp).asIdeal :=
      (liesOver_span_iff_liesOver_ratPrimePlace hp Q).mp hQover
    let u : HeightOneSpectrum (𝓞 F₀) :=
      ⟨Q, hQ, Ideal.ne_bot_of_liesOver_of_ne_bot (ratPrimePlace p hp).ne_bot Q⟩
    exact (Ideal.ramificationIdx_eq_one_iff (R := ℤ) (q := Q)).mp
      (hsplit_F₀_Z p hp (Finset.mem_insert_self p B) u).1
  let K₁ : IntermediateField ℚ (SeparableClosure ℚ) := K ⊔ F₀
  have hfinK₁ : FiniteDimensional ℚ K₁ := finiteDimensional_sup K F₀
  have hgalK₁ : IsGalois ℚ K₁ := isGalois_sup K F₀
  have hK₁_real : IsTotallyReal K₁ := isTotallyReal_sup hK_real hF₀_real
  have hK₁_unr_p : IsUnramifiedAtPrime K₁ p := isUnramifiedAtPrime_sup hK_unr_p hF₀_unr_p
  have hcop_KF₀ : Nat.Coprime (Module.finrank ℚ K) (Module.finrank ℚ F₀) := by
    rw [hdeg_F₀]; exact hcop.pow_right N
  have hinf_KF₀ : K ⊓ F₀ = ⊥ :=
    inf_eq_of_coprime_finrank (bot_le : Qbot ≤ K) hbotF₀ (by
      rw [hQbot_fin1, Nat.div_one, Nat.div_one]
      exact hcop_KF₀)
  let eFib : galFiberProdSubgroup (bot_le : Qbot ≤ K) hbotF₀ ≃*
      (K ≃ₐ[ℚ] K) × (F₀ ≃ₐ[ℚ] F₀) :=
    { toFun := fun g ↦ g.1
      invFun := fun g ↦ ⟨g, by
        rw [mem_galFiberProdSubgroup_iff]
        exact (htriv_bot _).trans (htriv_bot _).symm⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let eSwap : (F₀ ≃ₐ[ℚ] F₀) × (K ≃ₐ[ℚ] K) ≃* (K ≃ₐ[ℚ] K) × (F₀ ≃ₐ[ℚ] F₀) :=
    MulEquiv.prodComm
  let eK₁ : (Multiplicative (ZMod (p ^ N)) × (K ≃ₐ[ℚ] K)) ≃* (K₁ ≃ₐ[ℚ] K₁) :=
    ((MulEquiv.prodCongr eF₀_z (MulEquiv.refl (K ≃ₐ[ℚ] K))).trans eSwap).trans
      ((galSupEquivFiberProd (bot_le : Qbot ≤ K) hbotF₀ hinf_KF₀).trans eFib).symm
  have heK₁_resK : ∀ (y : Multiplicative (ZMod (p ^ N))) (σ : K ≃ₐ[ℚ] K),
      (IntermediateField.inclusion (le_sup_left : K ≤ K₁)).restrictNormalHom
        (eK₁ (y, σ)) = σ := by
    intro y σ
    have hcoe := coe_galSupEquivFiberProd_apply (bot_le : Qbot ≤ K) hbotF₀ hinf_KF₀
      (eK₁ (y, σ))
    have hpair : eFib (galSupEquivFiberProd (bot_le : Qbot ≤ K) hbotF₀ hinf_KF₀
        (eK₁ (y, σ))) = (σ, eF₀_z y) :=
      ((galSupEquivFiberProd (bot_le : Qbot ≤ K) hbotF₀ hinf_KF₀).trans eFib).apply_symm_apply
        (σ, eF₀_z y)
    have hleft : ((galSupEquivFiberProd (bot_le : Qbot ≤ K) hbotF₀ hinf_KF₀
        (eK₁ (y, σ)) : (K ≃ₐ[ℚ] K) × (F₀ ≃ₐ[ℚ] F₀))).1 = σ :=
      congrArg Prod.fst hpair
    rw [hcoe, IntermediateField.restrictNormalHomSupProd_apply] at hleft
    change _ = σ
    rw [restrictNormal_to_inclusion (le_sup_left : K ≤ K₁)]
    exact hleft
  let gen_z : Multiplicative (ZMod (p ^ N)) := Multiplicative.ofAdd 1
  have hord_gen : orderOf gen_z = p ^ N := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  let σ₀ : K₁ ≃ₐ[ℚ] K₁ := eK₁ (gen_z, 1)
  have hord_σ₀ : orderOf σ₀ = p ^ N := by
    have hord_prod : orderOf (gen_z, (1 : K ≃ₐ[ℚ] K)) = p ^ N := by
      rw [Prod.orderOf, hord_gen, orderOf_one, Nat.lcm_one_right]
    exact (eK₁.orderOf_eq _).trans hord_prod
  have hdeg_K₁ : Module.finrank ℚ K₁ = Module.finrank ℚ K * p ^ N := by
    have hmul_sup := finrank_sup_mul_finrank_eq_of_inf_eq (bot_le : Qbot ≤ K) hbotF₀ hinf_KF₀
    rw [hQbot_fin1, mul_one, hdeg_F₀] at hmul_sup
    exact hmul_sup
  refine ⟨K₁, le_sup_left, hfinK₁, hgalK₁, eK₁, σ₀, hK₁_real, hK₁_unr_p, hdeg_K₁, hord_σ₀,
    heK₁_resK, fun r hr hrB v _ ↦ splitsCompletely_sup_left hr
      (fun wF _ ↦ hsplit_F₀_Z r hr (Finset.mem_insert_of_mem hrB) wF) v⟩

private lemma realize_odd_case4_cover
    {p : ℕ} (hp : p.Prime)
    {P : Type} [Group P] [Finite P] (hP : IsPGroup p P)
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (hK_real : IsTotallyReal K) (hcop : Nat.Coprime (Module.finrank ℚ K) p)
    (hK_unr_p : IsUnramifiedAtPrime K p)
    (φ : (K ≃ₐ[ℚ] K) →* MulAut P) (B : Finset ℕ)
    (m n₀ : ℕ)
    (ψ : (Multiplicative (ZMod (p ^ (m + n₀))) × (K ≃ₐ[ℚ] K)) →*
      MulAut (Multiplicative (ZMod (p ^ m))))
    (π : Multiplicative (ZMod (p ^ m)) ⋊[ψ]
      (Multiplicative (ZMod (p ^ (m + n₀))) × (K ≃ₐ[ℚ] K)) →* P ⋊[φ] (K ≃ₐ[ℚ] K))
    (hπ_surj : Function.Surjective π)
    (hπ_right : SemidirectProduct.rightHom.comp π =
      (MonoidHom.snd (Multiplicative (ZMod (p ^ (m + n₀)))) (K ≃ₐ[ℚ] K)).comp
        SemidirectProduct.rightHom) :
    ∃ (L : IntermediateField ℚ (SeparableClosure ℚ)) (hKL : K ≤ L)
      (hfinL : FiniteDimensional ℚ L) (_ : IsGalois ℚ L)
      (e : P ⋊[φ] (K ≃ₐ[ℚ] K) ≃* (L ≃ₐ[ℚ] L)),
      IsTotallyReal L ∧
      (∀ (x : P) (σ : K ≃ₐ[ℚ] K),
        (IntermediateField.inclusion hKL).restrictNormalHom (e ⟨x, σ⟩) = σ) ∧
      (let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
       let _ : NumberField K := NumberField.of_module_finite ℚ K
       let _ : NumberField L := @NumberField.of_module_finite ℚ L _ _ _ _ hfinL
       ∀ (r : ℕ) (hr : r.Prime), r ∈ B →
         ∀ (w' : HeightOneSpectrum (𝓞 L)) [w'.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal],
           w'.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w'.asIdeal.inertiaDeg (𝓞 K) = 1) ∧
      (∀ r ∈ B, IsUnramifiedAtPrime K r → IsUnramifiedAtPrime L r) ∧
      HasDoubleSylowPlace L p ∧
      (HasDoubleSylowPlaces K → HasDoubleSylowPlaces L) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero (p ^ (m + n₀)) := ⟨(pow_pos hp.pos (m + n₀)).ne'⟩
  obtain ⟨K₁, hKK₁, hfinK₁, hgalK₁, eK₁, σ₀, hK₁_real, hK₁_unr_p, hdeg_K₁, hord_σ₀,
    heK₁_resK, hsplit_KK₁_B⟩ :=
    exists_cyclic_compositum_base_for_case4 hp K hK_real hcop hK_unr_p (m + n₀) B
  have _ : FiniteDimensional ℚ K₁ := hfinK₁
  have _ : IsGalois ℚ K₁ := hgalK₁
  let ψE : (K₁ ≃ₐ[ℚ] K₁) →* MulAut (Multiplicative (ZMod (p ^ m))) :=
    ψ.comp eK₁.symm.toMonoidHom
  have hE_step_all :=
    exists_split_cyclic_primePow_over_base K₁ hK₁_real hp m hK₁_unr_p ψE σ₀ B
  rcases hE_step_all with ⟨E, hK₁E, hfinE, hgalE, eE₀, q₁, q₂, hq₁, hq₂, hq_ne, _, _, hdeg_K₁E,
    hE_real, heE₀_res, hsplit_K₁E_B, _, hdeg_Eq₁, hdeg_Eq₂⟩
  have _ : FiniteDimensional ℚ E := hfinE
  have _ : IsGalois ℚ E := hgalE
  let _ : _root_.Algebra K K₁ := (IntermediateField.inclusion hKK₁).toAlgebra
  let _ : _root_.Algebra K₁ E := (IntermediateField.inclusion hK₁E).toAlgebra
  let hKE : K ≤ E := hKK₁.trans hK₁E
  let _ : _root_.Algebra K E := (IntermediateField.inclusion hKE).toAlgebra
  have _ : IsScalarTower ℚ K₁ E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K K₁ E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Module.Free ℚ K₁ := Module.Free.of_divisionRing ℚ K₁
  have _ : Module.Free K₁ E := Module.Free.of_divisionRing K₁ E
  let G_cov := Multiplicative (ZMod (p ^ m)) ⋊[ψ]
    (Multiplicative (ZMod (p ^ (m + n₀))) × (K ≃ₐ[ℚ] K))
  let eE : G_cov ≃* (E ≃ₐ[ℚ] E) :=
    (SemidirectProduct.congr (MulEquiv.refl _) eK₁ fun g ↦ by
      ext z; simp [ψE]).trans eE₀
  let projK : G_cov →* (K ≃ₐ[ℚ] K) :=
    (MonoidHom.snd (Multiplicative (ZMod (p ^ (m + n₀)))) (K ≃ₐ[ℚ] K)).comp
      SemidirectProduct.rightHom
  have hprojK : ∀ g : G_cov,
      (IntermediateField.inclusion hKE).restrictNormalHom (eE g) = projK g := fun g ↦ by
    rw [← restrictNormalHom_comp_inclusion hKK₁ hK₁E hKE]
    have hE_step : (IntermediateField.inclusion hK₁E).restrictNormalHom (eE g) =
        eK₁ g.right := by
      rw [restrictNormal_to_inclusion hK₁E]
      exact heE₀_res g.left (eK₁ g.right)
    rw [hE_step]
    exact heK₁_resK g.right.1 g.right.2
  have hπ_right' : ∀ g : G_cov, (π g).right = projK g := fun g ↦ by
    change (SemidirectProduct.rightHom.comp π) g = projK g
    rw [hπ_right]
  obtain ⟨L, hKL, -, hfinL, hgalL, eL, heL_res, hL_real, hL_double, hL_split_of_E⟩ :=
    exists_relative_subfield_of_surjective hKE eE projK hprojK π hπ_surj hπ_right'
  have hE_p : HasDoubleSylowPlace E p := by
    have hdeg_E : Module.finrank ℚ E = Module.finrank ℚ K * p ^ (2 * m + n₀) := by
      have hmul_E := Module.finrank_mul_finrank ℚ K₁ E
      rw [hdeg_K₁, hdeg_K₁E, mul_assoc, ← pow_add,
        show m + n₀ + m = 2 * m + n₀ by ring] at hmul_E
      exact hmul_E.symm
    rw [hasDoubleSylowPlace_iff]
    let _ : NumberField E := NumberField.of_module_finite ℚ E
    have hK0 : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
    have hpm0 : p ^ (2 * m + n₀) ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hfacK : (Module.finrank ℚ K).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd ↦
        hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hd dvd_rfl)
    have hfacE : (Module.finrank ℚ E).factorization p = 2 * m + n₀ := by
      rw [hdeg_E, Nat.factorization_mul hK0 hpm0, Finsupp.add_apply, hfacK, zero_add,
        hp.factorization_pow, Finsupp.single_eq_same]
    refine ⟨ratPrimePlace q₁ hq₁, ratPrimePlace q₂ hq₂,
      fun h ↦ hq_ne (by
        have hg := congrArg Rat.HeightOneSpectrum.natGenerator h
        rwa [natGenerator_ratPrimePlace, natGenerator_ratPrimePlace] at hg),
      fun w₁ _ ↦ ?_, fun w₂ _ ↦ ?_⟩
    · rw [hfacE, hdeg_Eq₁ w₁, hord_σ₀, ← pow_add, show m + (m + n₀) = 2 * m + n₀ by ring]
    · rw [hfacE, hdeg_Eq₂ w₂, hord_σ₀, ← pow_add, show m + (m + n₀) = 2 * m + n₀ by ring]
  have hsplit_E_B :
      let _ : _root_.Algebra K E := (IntermediateField.inclusion hKE).toAlgebra
      let _ : NumberField K := NumberField.of_module_finite ℚ K
      let _ : NumberField E := NumberField.of_module_finite ℚ E
      ∀ (r : ℕ) (hr : r.Prime), r ∈ B →
        ∀ (u : HeightOneSpectrum (𝓞 E)) [u.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal],
          u.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ u.asIdeal.inertiaDeg (𝓞 K) = 1 :=
    fun r hr hrB u _ ↦
      splitsCompletely_trans_tower hKK₁ hK₁E hr
        (fun v _ ↦ hsplit_KK₁_B r hr hrB v)
        (fun w'' _ ↦ hsplit_K₁E_B r hr hrB w'') u
  have hsplit_L_B :
      let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
      let _ : NumberField K := NumberField.of_module_finite ℚ K
      let _ : NumberField L := @NumberField.of_module_finite ℚ L _ _ _ _ hfinL
      ∀ (r : ℕ) (hr : r.Prime), r ∈ B →
        ∀ (w' : HeightOneSpectrum (𝓞 L)) [w'.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal],
          w'.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w'.asIdeal.inertiaDeg (𝓞 K) = 1 :=
    fun r hr hrB w' _ ↦ hL_split_of_E hr (fun u _ ↦ hsplit_E_B r hr hrB u) w'
  have _ : FiniteDimensional ℚ L := hfinL
  have _ : IsGalois ℚ L := hgalL
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hP
  have hdeg_KL :
      (let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
       Module.finrank K L = p ^ a) :=
    (finrank_semidirect_eq hKL eL).trans ha
  have hLp : HasDoubleSylowPlace L p := hL_double p hE_p
  exact ⟨L, hKL, hfinL, hgalL, eL, hL_real hE_real, heL_res, hsplit_L_B,
    unramified_of_splits_over_base hKL hsplit_L_B, hLp,
    hasDoubleSylowPlaces_of_coprime_pExtension hKL hp ⟨a, hdeg_KL⟩ hLp⟩

/-- **Realization of odd-prime metacyclic coprime semidirect extensions** (conditional on the
rank-two homocyclic realization step `h_homocyclic`):
given a finite totally real Galois extension `K / ℚ` inside `SeparableClosure ℚ`, an odd prime
`p ≥ 3` coprime to `[K : ℚ]` at which `K` is unramified, a finite metacyclic `p`-group `P` with
action `φ : (K ≃ₐ[ℚ] K) →* MulAut P`, and a finite avoidance set `B : Finset ℕ`, there exists
a finite totally real Galois extension `L / ℚ` containing `K` with:
- `P ⋊[φ] (K ≃ₐ[ℚ] K) ≃* (L ≃ₐ[ℚ] L)` compatible with
  `(IntermediateField.inclusion hKL).restrictNormalHom`;
- complete splitting over `K` at every prime `r ∈ B` (hence preserving unramifiedness at `B`);
- `HasDoubleSylowPlace L p` and `HasDoubleSylowPlaces K → HasDoubleSylowPlaces L`. -/
theorem exists_odd_metacyclic_coprime_realization_of_homocyclic
    (h_homocyclic :
      ∀ {p : ℕ}, p.Prime → 3 ≤ p → ∀ k ≥ 1,
        ∀ (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K],
          IsTotallyReal K → Nat.Coprime (Module.finrank ℚ K) p → IsUnramifiedAtPrime K p →
        ∀ (ψ : (K ≃ₐ[ℚ] K) →* MulAut (Multiplicative (ZMod (p ^ k) × ZMod (p ^ k))))
          (B : Finset ℕ),
          ∃ (L : IntermediateField ℚ (SeparableClosure ℚ)) (hKL : K ≤ L)
            (hfinL : FiniteDimensional ℚ L) (_ : IsGalois ℚ L)
            (e : Multiplicative (ZMod (p ^ k) × ZMod (p ^ k)) ⋊[ψ] (K ≃ₐ[ℚ] K) ≃*
              (L ≃ₐ[ℚ] L)),
            IsTotallyReal L ∧
            (∀ (z : Multiplicative (ZMod (p ^ k) × ZMod (p ^ k))) (σ : K ≃ₐ[ℚ] K),
              (IntermediateField.inclusion hKL).restrictNormalHom (e ⟨z, σ⟩) = σ) ∧
            (let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
             let _ : NumberField K := NumberField.of_module_finite ℚ K
             let _ : NumberField L := @NumberField.of_module_finite ℚ L _ _ _ _ hfinL
             ∀ (r : ℕ) (hr : r.Prime), r ∈ B →
               ∀ (w' : HeightOneSpectrum (𝓞 L)) [w'.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal],
                 w'.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w'.asIdeal.inertiaDeg (𝓞 K) = 1) ∧
            HasDoubleSylowPlace L p)
    {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (P : Type) [Group P] [Finite P] (hP : IsPGroup p P) [Group.IsMetacyclic P]
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (hK_real : IsTotallyReal K) (hcop : Nat.Coprime (Module.finrank ℚ K) p)
    (hK_unr_p : IsUnramifiedAtPrime K p)
    (φ : (K ≃ₐ[ℚ] K) →* MulAut P) (B : Finset ℕ) :
    ∃ (L : IntermediateField ℚ (SeparableClosure ℚ)) (hKL : K ≤ L)
      (hfinL : FiniteDimensional ℚ L) (_ : IsGalois ℚ L)
      (e : P ⋊[φ] (K ≃ₐ[ℚ] K) ≃* (L ≃ₐ[ℚ] L)),
      IsTotallyReal L ∧
      (∀ (x : P) (σ : K ≃ₐ[ℚ] K),
        (IntermediateField.inclusion hKL).restrictNormalHom (e ⟨x, σ⟩) = σ) ∧
      (let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
       let _ : NumberField K := NumberField.of_module_finite ℚ K
       let _ : NumberField L := @NumberField.of_module_finite ℚ L _ _ _ _ hfinL
       ∀ (r : ℕ) (hr : r.Prime), r ∈ B →
         ∀ (w' : HeightOneSpectrum (𝓞 L)) [w'.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal],
           w'.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w'.asIdeal.inertiaDeg (𝓞 K) = 1) ∧
      (∀ r ∈ B, IsUnramifiedAtPrime K r → IsUnramifiedAtPrime L r) ∧
      HasDoubleSylowPlace L p ∧
      (HasDoubleSylowPlaces K → HasDoubleSylowPlaces L) := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  have hcop_G : Nat.Coprime (Nat.card (K ≃ₐ[ℚ] K)) p := by
    rwa [IsGalois.card_aut_eq_finrank ℚ K]
  rcases odd_metacyclic_coprime_cases hp hp3 hP φ hcop_G with
    hcyc | ⟨_, k, hk1, ⟨eP⟩⟩ | ⟨hcomm, A, B_sub, hA_cyc, hB_cyc, hA_inv, hB_inv, hAB_inf, hAB_sup⟩ |
      ⟨m, n₀, ψ, π, hπ_surj, hπ_right⟩
  · have _ : IsCyclic P := hcyc
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hP
    have _ : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
    obtain ⟨eC⟩ := nonempty_zmodMulEquiv_of_isCyclic hm
    let ψ_z : (K ≃ₐ[ℚ] K) →* MulAut (Multiplicative (ZMod (p ^ m))) :=
      ((MulAut.congr eC.symm).toMonoidHom).comp φ
    obtain ⟨L, hKL, hfinL, hgalL, e₀, q₁, q₂, hq₁, hq₂, hq_ne, -, -, hdeg_KL,
      hL_real, he₀_res, hsplit_B, hunr_B, hdeg_q₁, hdeg_q₂⟩ :=
      exists_split_cyclic_primePow_over_base K hK_real hp m hK_unr_p ψ_z 1 B
    have _ : FiniteDimensional ℚ L := hfinL
    have _ : IsGalois ℚ L := hgalL
    let eSemi : P ⋊[φ] (K ≃ₐ[ℚ] K) ≃*
        Multiplicative (ZMod (p ^ m)) ⋊[ψ_z] (K ≃ₐ[ℚ] K) :=
      semidirectCongrLeft eC.symm fun σ x ↦ by simp [ψ_z]
    let e : P ⋊[φ] (K ≃ₐ[ℚ] K) ≃* (L ≃ₐ[ℚ] L) := eSemi.trans e₀
    have he_res : ∀ (x : P) (σ : K ≃ₐ[ℚ] K),
        (IntermediateField.inclusion hKL).restrictNormalHom (e ⟨x, σ⟩) = σ := fun x σ ↦ by
      rw [restrictNormal_to_inclusion hKL]
      exact he₀_res (eC.symm x) σ
    have hLp : HasDoubleSylowPlace L p :=
      hasDoubleSylowPlace_of_split_cyclic_coprime hKL hp hcop hdeg_KL hq₁ hq₂ hq_ne
        (fun w₁ _ ↦ by simpa [orderOf_one] using hdeg_q₁ w₁)
        (fun w₂ _ ↦ by simpa [orderOf_one] using hdeg_q₂ w₂)
    exact ⟨L, hKL, hfinL, hgalL, e, hL_real, he_res, hsplit_B, hunr_B, hLp,
      hasDoubleSylowPlaces_of_coprime_pExtension hKL hp ⟨m, hdeg_KL⟩ hLp⟩
  · let ψ_z : (K ≃ₐ[ℚ] K) →* MulAut (Multiplicative (ZMod (p ^ k) × ZMod (p ^ k))) :=
      ((MulAut.congr eP).toMonoidHom).comp φ
    obtain ⟨L, hKL, hfinL, hgalL, e₀, hL_real, he₀_res, hsplit_B, hLp⟩ :=
      h_homocyclic hp hp3 k hk1 K hK_real hcop hK_unr_p ψ_z B
    have _ : FiniteDimensional ℚ L := hfinL
    have _ : IsGalois ℚ L := hgalL
    let eSemi : P ⋊[φ] (K ≃ₐ[ℚ] K) ≃*
        Multiplicative (ZMod (p ^ k) × ZMod (p ^ k)) ⋊[ψ_z] (K ≃ₐ[ℚ] K) :=
      semidirectCongrLeft eP fun σ x ↦ by simp [ψ_z]
    let e : P ⋊[φ] (K ≃ₐ[ℚ] K) ≃* (L ≃ₐ[ℚ] L) := eSemi.trans e₀
    have he_res : ∀ (x : P) (σ : K ≃ₐ[ℚ] K),
        (IntermediateField.inclusion hKL).restrictNormalHom (e ⟨x, σ⟩) = σ := fun x σ ↦
      he₀_res (eP x) σ
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hP
    have hdeg_KL :
        (let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
         Module.finrank K L = p ^ a) :=
      (finrank_semidirect_eq hKL e).trans ha
    exact ⟨L, hKL, hfinL, hgalL, e, hL_real, he_res, hsplit_B,
      unramified_of_splits_over_base hKL hsplit_B, hLp,
      hasDoubleSylowPlaces_of_coprime_pExtension hKL hp ⟨a, hdeg_KL⟩ hLp⟩
  · exact @realize_odd_case3_invariant_prod p hp P _ _ hcomm hP K _ _ hK_real hcop hK_unr_p φ B
      A B_sub hA_cyc hB_cyc hA_inv hB_inv hAB_inf hAB_sup
  · exact realize_odd_case4_cover hp hP K hK_real hcop hK_unr_p φ B m n₀ ψ π hπ_surj hπ_right

/-- **Unconditional realization of odd-prime metacyclic coprime semidirect extensions**:
given a finite totally real Galois extension `K / ℚ` inside `SeparableClosure ℚ`, an odd prime
`p ≥ 3` coprime to `[K : ℚ]` at which `K` is unramified, a finite metacyclic `p`-group `P` with
action `φ : (K ≃ₐ[ℚ] K) →* MulAut P`, and a finite avoidance set `B : Finset ℕ`, there exists
a finite totally real Galois extension `L / ℚ` containing `K` with
`P ⋊[φ] (K ≃ₐ[ℚ] K) ≃* (L ≃ₐ[ℚ] L)` compatible with `restrictNormalHom`, splitting completely over
`K` at every prime `r ∈ B`, and satisfying `HasDoubleSylowPlace L p` and
`HasDoubleSylowPlaces K → HasDoubleSylowPlaces L`. -/
theorem exists_odd_metacyclic_coprime_realization
    {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (P : Type) [Group P] [Finite P] (hP : IsPGroup p P) [Group.IsMetacyclic P]
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (hK_real : IsTotallyReal K) (hcop : Nat.Coprime (Module.finrank ℚ K) p)
    (hK_unr_p : IsUnramifiedAtPrime K p)
    (φ : (K ≃ₐ[ℚ] K) →* MulAut P) (B : Finset ℕ) :
    ∃ (L : IntermediateField ℚ (SeparableClosure ℚ)) (hKL : K ≤ L)
      (hfinL : FiniteDimensional ℚ L) (_ : IsGalois ℚ L)
      (e : P ⋊[φ] (K ≃ₐ[ℚ] K) ≃* (L ≃ₐ[ℚ] L)),
      IsTotallyReal L ∧
      (∀ (x : P) (σ : K ≃ₐ[ℚ] K),
        (IntermediateField.inclusion hKL).restrictNormalHom (e ⟨x, σ⟩) = σ) ∧
      (let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
       let _ : NumberField K := NumberField.of_module_finite ℚ K
       let _ : NumberField L := @NumberField.of_module_finite ℚ L _ _ _ _ hfinL
       ∀ (r : ℕ) (hr : r.Prime), r ∈ B →
         ∀ (w' : HeightOneSpectrum (𝓞 L)) [w'.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal],
           w'.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w'.asIdeal.inertiaDeg (𝓞 K) = 1) ∧
      (∀ r ∈ B, IsUnramifiedAtPrime K r → IsUnramifiedAtPrime L r) ∧
      HasDoubleSylowPlace L p ∧
      (HasDoubleSylowPlaces K → HasDoubleSylowPlaces L) := by
  refine exists_odd_metacyclic_coprime_realization_of_homocyclic ?_ hp hp3 P hP K hK_real hcop
    hK_unr_p φ B
  intro q hq _ k hk K₀ _ _ hK₀_real hcop₀ hK₀_unr ψ₀ B₀
  have hcop_card : Nat.Coprime (Nat.card (K₀ ≃ₐ[ℚ] K₀)) q := by
    rwa [IsGalois.card_aut_eq_finrank ℚ K₀]
  have hex := exists_homocyclic_rankTwo_realization K₀ hK₀_real hq hk hcop_card hK₀_unr ψ₀ B₀
  rcases hex with ⟨L₀, hKL₀, hfinL₀, hgalL₀, e₀, -, hL₀_real, he₀_res, hsplit₀, -, hsylow₀⟩
  exact ⟨L₀, hKL₀, hfinL₀, hgalL₀, e₀, hL₀_real,
    fun z σ ↦ (restrictNormal_to_inclusion hKL₀ (e₀ ⟨z, σ⟩)).trans (he₀_res z σ),
    hsplit₀, hsylow₀⟩

end TauCeti.Algebra.SchacherSonnProof
