module

public import PaperLib.NumberTheory.UnitaryShimura.HermitianSpace
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic

import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-!
# Split-Prime Hermitian Lattice Trifurcation and Orthogonal Splitting

Local-global linear algebra of self-dual $\mathcal{O}_K$-lattices at a rational prime
$(p) = \mathfrak{p}\bar{\mathfrak{p}}$ split in an imaginary quadratic field $K$: classification
of ideals dividing $(p)$, the exclusive three-case trifurcation for the intersection lattice
$\tilde{\mathfrak{a}}_0 = \mathfrak{a} \cap x(W_0)$ of a norm-$p$ rank-one embedding
$x : W_0 \to_K W$, the $\mathfrak{p}$-type orthogonal direct-sum splitting
$\mathfrak{a} = \tilde{\mathfrak{a}}_0 \oplus \mathfrak{a}'$ into self-dual sublattices, ideal
torsion and $p^{-1}$-scaled quotient modules, and finite quotient cardinalities for rank-one
self-dual lattices.

## Main declarations

* `UnitaryShimura.ideal_eq_of_split_prime_le`: every ideal $I \ge (p)$ above a split prime
  $(p) = \mathfrak{p}\bar{\mathfrak{p}}$ equals $\top$, $\mathfrak{p}$, $\bar{\mathfrak{p}}$, or
  $(p)$.
* `UnitaryShimura.lattice_trifurcation`: exclusive disjunction
  $\tilde{\mathfrak{a}}_0 = x(\mathfrak{a}_0)$,
  $\mathfrak{p} \cdot \tilde{\mathfrak{a}}_0 = x(\mathfrak{a}_0)$, or
  $\bar{\mathfrak{p}} \cdot \tilde{\mathfrak{a}}_0 = x(\mathfrak{a}_0)$.
* `UnitaryShimura.restrictLattice`, `UnitaryShimura.lattice_pi_splitting`: subspace pullback of an
  $\mathcal{O}_K$-lattice and the $\mathfrak{p}$-type orthogonal splitting
  $\mathfrak{a} = \tilde{\mathfrak{a}}_0 \oplus \mathfrak{a}'$ into self-dual sublattices.
* `UnitaryShimura.idealTorsion`, `UnitaryShimura.invScaleLattice`, `UnitaryShimura.torsionQuot`,
  `UnitaryShimura.card_quot_rankOne_split`: ideal-torsion submodules, $p^{-1}$-scaled lattices,
  $\mathfrak{p}$-torsion quotients $(p^{-1} L / L)[\mathfrak{p}]$, and rank-one split-prime
  quotient isomorphisms and cardinalities.
-/

@[expose] public section

open scoped NumberField Pointwise

namespace UnitaryShimura

/-! ### Split-Prime Lattice Trifurcation and Orthogonal Splitting -/

section SplitIdealClassification
variable {K : Type*} [Field K]

/-- Every ideal $I \ge (p)$ of $\mathcal{O}_K$ above a split prime
$(p) = \mathfrak{p}\bar{\mathfrak{p}}$ equals $\top$, $\mathfrak{p}$, $\bar{\mathfrak{p}}$, or
$(p)$. -/
theorem ideal_eq_of_split_prime_le {p : ℕ} {𝔭 𝔭bar I : Ideal (𝓞 K)}
    (h𝔭_max : 𝔭.IsMaximal) (h𝔭bar_max : 𝔭bar.IsMaximal) (hne : 𝔭 ≠ 𝔭bar)
    (hprod : 𝔭 * 𝔭bar = Ideal.span {(p : 𝓞 K)}) (hle : Ideal.span {(p : 𝓞 K)} ≤ I) :
    I = ⊤ ∨ I = 𝔭 ∨ I = 𝔭bar ∨ I = Ideal.span {(p : 𝓞 K)} := by
  by_cases hI_top : I = ⊤
  · exact Or.inl hI_top
  have hle1 : 𝔭 * 𝔭bar ≤ I := hprod ▸ hle
  have hcop : 𝔭 ⊔ 𝔭bar = ⊤ := h𝔭_max.coprime_of_ne h𝔭bar_max hne
  have hsup_top : ∀ {M : Ideal (𝓞 K)}, M.IsMaximal → ¬ I ≤ M → I ⊔ M = ⊤ := fun {M} hM hnle ↦ by
    by_contra hnt; exact hnle (le_sup_left.trans_eq (hM.eq_of_le hnt le_sup_right).symm)
  have hle_or : I ≤ 𝔭 ∨ I ≤ 𝔭bar := by
    by_contra hnot; push Not at hnot
    have hmul : (I ⊔ 𝔭) * (I ⊔ 𝔭bar) ≤ I := by
      rw [Ideal.mul_sup, Ideal.sup_mul, Ideal.sup_mul]
      exact sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_right) (sup_le Ideal.mul_le_left hle1)
    rw [hsup_top h𝔭_max hnot.1, hsup_top h𝔭bar_max hnot.2, Ideal.top_mul] at hmul
    exact hI_top (top_unique hmul)
  by_cases hI𝔭 : I ≤ 𝔭
  · by_cases hI𝔭bar : I ≤ 𝔭bar
    · right; right; right; apply le_antisymm _ hle; rw [← hprod]
      have h1 : I * (𝔭 ⊔ 𝔭bar) ≤ 𝔭 * 𝔭bar := by
        rw [Ideal.mul_sup]
        exact sup_le (by rw [mul_comm]; exact Ideal.mul_mono_right hI𝔭bar) (Ideal.mul_mono_left hI𝔭)
      rwa [hcop, Ideal.mul_top] at h1
    · right; left; apply le_antisymm hI𝔭
      have hmul : 𝔭 * (I ⊔ 𝔭bar) ≤ I := by rw [Ideal.mul_sup]; exact sup_le Ideal.mul_le_right hle1
      rwa [hsup_top h𝔭bar_max hI𝔭bar, Ideal.mul_top] at hmul
  · have hI𝔭bar : I ≤ 𝔭bar := hle_or.resolve_left hI𝔭
    right; right; left; apply le_antisymm hI𝔭bar
    have hmul : (I ⊔ 𝔭) * 𝔭bar ≤ I := by rw [Ideal.sup_mul]; exact sup_le Ideal.mul_le_left hle1
    rwa [hsup_top h𝔭_max hI𝔭, Ideal.top_mul] at hmul

/-- Pullback of an $\mathcal{O}_K$-submodule $a \le V$ along a $K$-subspace inclusion
$W \hookrightarrow V$, representing $a \cap W$ as an $\mathcal{O}_K$-submodule of $W$. -/
def restrictLattice {V : Type*} [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (W : Submodule K V) (a : Submodule (𝓞 K) V) : Submodule (𝓞 K) W :=
  a.comap (W.subtype.restrictScalars (𝓞 K))

@[simp, grind =] theorem mem_restrictLattice_iff {V : Type*} [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (W : Submodule K V) (a : Submodule (𝓞 K) V) (w : W) :
    w ∈ restrictLattice W a ↔ (w : V) ∈ a := Iff.rfl

/-- The $I$-torsion submodule $M[I] = \{m \in M \mid \forall r \in I, r \cdot m = 0\}$ for an ideal
$I$ of $\mathcal{O}_K$. -/
def idealTorsion {M : Type*} [AddCommGroup M] [Module (𝓞 K) M] (I : Ideal (𝓞 K)) :
    Submodule (𝓞 K) M where
  carrier := {m : M | ∀ r ∈ I, r • m = 0}
  zero_mem' := by intro r _; exact smul_zero r
  add_mem' := fun {m₁ m₂} h₁ h₂ r hr ↦ by rw [smul_add, h₁ r hr, h₂ r hr, add_zero]
  smul_mem' := fun c {m} hm r hr ↦ by rw [smul_comm, hm r hr, smul_zero]

@[simp, grind =] theorem mem_idealTorsion_iff {M : Type*} [AddCommGroup M] [Module (𝓞 K) M]
    (I : Ideal (𝓞 K)) {m : M} : m ∈ idealTorsion I ↔ ∀ r ∈ I, r • m = 0 := Iff.rfl

/-- Inverse scaling $p^{-1} L = \{v \in V \mid p \cdot v \in L\}$ of an $\mathcal{O}_K$-submodule
$L \le V$ by a natural number $p$. -/
def invScaleLattice {V : Type*} [AddCommGroup V] [Module (𝓞 K) V]
    (p : ℕ) (L : Submodule (𝓞 K) V) : Submodule (𝓞 K) V :=
  L.comap (LinearMap.lsmul (𝓞 K) V (p : 𝓞 K))

@[simp, grind =] theorem mem_invScaleLattice_iff {V : Type*} [AddCommGroup V] [Module (𝓞 K) V]
    (p : ℕ) (L : Submodule (𝓞 K) V) {v : V} :
    v ∈ invScaleLattice p L ↔ (p : 𝓞 K) • v ∈ L := Iff.rfl

/-- The $I$-torsion quotient $(p^{-1} L / L)[I]$ for an $\mathcal{O}_K$-submodule $L$ inside an
$\mathcal{O}_K$-module $V$. -/
abbrev torsionQuot {V : Type*} [AddCommGroup V] [Module (𝓞 K) V]
    (p : ℕ) (I : Ideal (𝓞 K)) (L : Submodule (𝓞 K) V) : Type _ :=
  idealTorsion I (M := ↥(invScaleLattice p L) ⧸ Submodule.comap (invScaleLattice p L).subtype L)

end SplitIdealClassification

section SplitPrimeLattices
variable {K : Type*} [Field K] [NumberField K] {σ : K ≃ₐ[ℚ] K}

/-- **Split-prime lattice trifurcation**: For a split prime $(p) = \mathfrak{p}\bar{\mathfrak{p}}$
and $x : W_0 \to_K W$ mapping a rank-one self-dual lattice $\mathfrak{a}_0$ into a self-dual
lattice $\mathfrak{a}$ with $h(x(w), x(w')) = p \cdot h_0(w, w')$, the intersection lattice
$\tilde{\mathfrak{a}}_0 = \mathfrak{a} \cap x(W_0)$ satisfies **exactly one** of:
$\tilde{\mathfrak{a}}_0 = x(\mathfrak{a}_0)$,
$\mathfrak{p} \cdot \tilde{\mathfrak{a}}_0 = x(\mathfrak{a}_0)$, or
$\bar{\mathfrak{p}} \cdot \tilde{\mathfrak{a}}_0 = x(\mathfrak{a}_0)$. -/
theorem lattice_trifurcation [Algebra.IsQuadraticExtension ℚ K]
    {V₀ V : Type*} [AddCommGroup V₀] [Module K V₀] [Module (𝓞 K) V₀] [IsScalarTower (𝓞 K) K V₀]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (H₀ : HermitianSpace K σ V₀) (H : HermitianSpace K σ V) (hσ : σ ≠ 1)
    {p : ℕ} (hp : p.Prime) {𝔭 𝔭bar : Ideal (𝓞 K)}
    (h𝔭_max : 𝔭.IsMaximal) (h𝔭bar_max : 𝔭bar.IsMaximal) (hne : 𝔭 ≠ 𝔭bar)
    (hprod : 𝔭 * 𝔭bar = Ideal.span {(p : 𝓞 K)})
    {a₀ : Submodule (𝓞 K) V₀} (ha₀_sd : IsSelfDual H₀ a₀)
    (ha₀_ne : ∃ w ∈ a₀, w ≠ 0)
    (hspan₀ : ∀ w₁ w₂ : V₀, w₁ ≠ 0 → ∃ c : K, w₂ = c • w₁)
    {a : Submodule (𝓞 K) V} (ha_sd : IsSelfDual H a)
    (x : V₀ →ₗ[K] V) (hx_map : ∀ w ∈ a₀, x w ∈ a)
    (hx_norm : ∀ w w' : V₀, H.form (x w) (x w') = algebraMap ℚ K (p : ℚ) * H₀.form w w') :
    let xO : V₀ →ₗ[𝓞 K] V := x.restrictScalars (𝓞 K)
    let W0 : Submodule (𝓞 K) V := (LinearMap.range x).restrictScalars (𝓞 K)
    let a0t : Submodule (𝓞 K) V := a ⊓ W0
    let xa₀ : Submodule (𝓞 K) V := Submodule.map xO a₀
    (a0t = xa₀ ∨ 𝔭 • a0t = xa₀ ∨ 𝔭bar • a0t = xa₀) ∧
    ¬ (a0t = xa₀ ∧ 𝔭 • a0t = xa₀) ∧
    ¬ (a0t = xa₀ ∧ 𝔭bar • a0t = xa₀) ∧
    ¬ (𝔭 • a0t = xa₀ ∧ 𝔭bar • a0t = xa₀) := by
  intro xO W0 a0t xa₀
  have hpK : algebraMap ℚ K (p : ℚ) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hx_inj : Function.Injective x := fun w₁ w₂ hw ↦ sub_eq_zero.mp <|
    H₀.nondegenerate (w₁ - w₂) fun u ↦ by
      have h0 : H.form (x (w₁ - w₂)) (x u) = 0 := by rw [map_sub, hw, sub_self, H.form_zero_left]
      rw [hx_norm] at h0; exact (mul_eq_zero.mp h0).resolve_left hpK
  let M : Submodule (𝓞 K) V₀ := a.comap xO
  have hM_map : Submodule.map xO M = a0t := by
    ext v
    simp only [Submodule.mem_map, a0t, W0, Submodule.mem_inf, Submodule.restrictScalars_mem,
      LinearMap.mem_range, xO, LinearMap.coe_restrictScalars]
    exact ⟨fun ⟨w, hw, hvw⟩ ↦ ⟨hvw ▸ hw, w, hvw⟩,
      fun ⟨hva, w, hvw⟩ ↦ ⟨w, by change x w ∈ a; rw [hvw]; exact hva, hvw⟩⟩
  have ha₀_le_M : a₀ ≤ M := fun w hw ↦ hx_map w hw
  have hpM_le : (p : 𝓞 K) • M ≤ a₀ := by
    rintro _ ⟨w, hw, rfl⟩
    rw [← ha₀_sd, mem_hermitianDual_iff]; intro w' hw'
    change H₀.form ((p : 𝓞 K) • w) w' ∈ Set.range (algebraMap (𝓞 K) K)
    rw [← algebraMap_smul K (p : 𝓞 K) w, H₀.form_smul_left,
      show algebraMap (𝓞 K) K (p : 𝓞 K) = algebraMap ℚ K (p : ℚ) by simp, ← hx_norm w w']
    exact (ha_sd.symm ▸ hw : x w ∈ hermitianDual H a) (x w') (hx_map w' hw')
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := ha₀_ne
  have hw₀_form : H₀.form w₀ w₀ ≠ 0 := fun h0 ↦ hw₀_ne <| H₀.nondegenerate w₀ fun u ↦ by
    obtain ⟨c, rfl⟩ := hspan₀ w₀ u hw₀_ne; rw [H₀.form_smul_right, h0, mul_zero]
  have hpM_ne : (p : 𝓞 K) • M ≠ a₀ := by
    intro heq
    have hM_le_a₀ : M ≤ a₀ := fun m hm ↦ by
      rw [← ha₀_sd, mem_hermitianDual_iff]; intro v hv
      obtain ⟨m', hm', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists v (p : 𝓞 K) M).mp
        (heq.symm ▸ hv)
      rw [← algebraMap_smul K (p : 𝓞 K) m', H₀.form_smul_right,
        show algebraMap (𝓞 K) K (p : 𝓞 K) = algebraMap ℚ K (p : ℚ) by simp, σ.commutes,
        ← hx_norm m m']
      exact (ha_sd.symm ▸ hm : x m ∈ hermitianDual H a) (x m') hm'
    have hpa₀ : (p : 𝓞 K) • a₀ = a₀ := by rwa [le_antisymm hM_le_a₀ ha₀_le_M] at heq
    have hdiv : ∀ k : ℕ, ∃ u ∈ a₀, w₀ = ((p : 𝓞 K) ^ k) • u := fun k ↦ by
      induction k with
      | zero => exact ⟨w₀, hw₀_mem, by simp⟩
      | succ k ih =>
        obtain ⟨u, hu, rfl⟩ := ih
        obtain ⟨u', hu', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists u (p : 𝓞 K) a₀).mp
          (hpa₀.symm ▸ hu)
        exact ⟨u', hu', by rw [pow_succ, mul_smul]⟩
    obtain ⟨α, hα⟩ := (ha₀_sd.symm ▸ hw₀_mem : w₀ ∈ hermitianDual H₀ a₀) w₀ hw₀_mem
    have hα0 : α ≠ 0 := fun h0 ↦ hw₀_form (by rw [← hα, h0, map_zero])
    have hnorm0 : Algebra.norm ℤ α ≠ 0 := fun h0 ↦
      norm_ne_zero_of_ne_zero hσ
        (show (α : K) ≠ 0 from fun h ↦ hα0 (NumberField.RingOfIntegers.coe_injective h))
        (by rw [← Algebra.coe_norm_int, h0, Int.cast_zero])
    have hle_all : ∀ k : ℕ, p ^ k ≤ (Algebra.norm ℤ α).natAbs := fun k ↦ by
      obtain ⟨u, hu, hwu⟩ := hdiv k
      obtain ⟨β, hβ⟩ := (ha₀_sd.symm ▸ hu : u ∈ hermitianDual H₀ a₀) w₀ hw₀_mem
      have hdvd : (p : 𝓞 K) ^ k ∣ α := ⟨β, FaithfulSMul.algebraMap_injective (𝓞 K) K <| by
        have h1 : H₀.form w₀ w₀ = algebraMap (𝓞 K) K ((p : 𝓞 K) ^ k) * H₀.form u w₀ := by
          nth_rw 1 [hwu]
          rw [← algebraMap_smul K ((p : 𝓞 K) ^ k) u, H₀.form_smul_left]
        rw [hα, h1, map_mul, hβ]⟩
      obtain ⟨γ, hγ⟩ := hdvd
      have hNp : Algebra.norm ℤ (p : 𝓞 K) = (p : ℤ) ^ 2 := by
        apply Int.cast_injective (α := K)
        have hcoe : ((Algebra.norm ℤ (p : 𝓞 K) : ℤ) : K) =
            algebraMap ℚ K (Algebra.norm ℚ ((p : 𝓞 K) : K)) := by
          rw [show ((Algebra.norm ℤ (p : 𝓞 K) : ℤ) : K) =
            algebraMap ℚ K ((Algebra.norm ℤ (p : 𝓞 K) : ℤ) : ℚ) by simp, Algebra.coe_norm_int]
        rw [hcoe, algebraMap_norm_eq_mul_conj hσ,
          show ((p : 𝓞 K) : K) = algebraMap ℚ K (p : ℚ) by simp, σ.commutes]
        push_cast; ring
      have hN : (p : ℤ) ^ (2 * k) ∣ Algebra.norm ℤ α :=
        ⟨Algebra.norm ℤ γ, by rw [hγ, map_mul, map_pow, hNp, ← pow_mul]⟩
      have hdvd_nat : p ^ (2 * k) ∣ (Algebra.norm ℤ α).natAbs := by
        simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hN
      exact (Nat.pow_le_pow_right hp.pos (by omega : k ≤ 2 * k)).trans
        (Nat.le_of_dvd (Int.natAbs_pos.mpr hnorm0) hdvd_nat)
    exact absurd (hle_all (Algebra.norm ℤ α).natAbs) (not_le.mpr (Nat.lt_pow_self hp.one_lt))
  let φ : V₀ ≃ₗ[K] K := LinearEquiv.ofBijective
    { toFun := fun u ↦ H₀.form u w₀ / H₀.form w₀ w₀
      map_add' := fun u₁ u₂ ↦ by rw [map_add, LinearMap.add_apply, add_div]
      map_smul' := fun c u ↦ by
        change H₀.form (c • u) w₀ / H₀.form w₀ w₀ = c * (H₀.form u w₀ / H₀.form w₀ w₀)
        rw [H₀.form_smul_left, mul_div_assoc] }
    ⟨fun u₁ u₂ hu ↦ by
      obtain ⟨c₁, rfl⟩ := hspan₀ w₀ u₁ hw₀_ne; obtain ⟨c₂, rfl⟩ := hspan₀ w₀ u₂ hw₀_ne
      change H₀.form (c₁ • w₀) w₀ / H₀.form w₀ w₀ = H₀.form (c₂ • w₀) w₀ / H₀.form w₀ w₀ at hu
      rw [H₀.form_smul_left, H₀.form_smul_left, mul_div_cancel_right₀ _ hw₀_form,
        mul_div_cancel_right₀ _ hw₀_form] at hu; rw [hu],
     fun c ↦ ⟨c • w₀, by
      change H₀.form (c • w₀) w₀ / H₀.form w₀ w₀ = c
      rw [H₀.form_smul_left, mul_div_cancel_right₀ _ hw₀_form]⟩⟩
  obtain ⟨α₀, hα₀⟩ := (ha₀_sd.symm ▸ hw₀_mem : w₀ ∈ hermitianDual H₀ a₀) w₀ hw₀_mem
  have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ hw₀_form (by rw [← hα₀, h0, map_zero])
  let φO : V₀ →ₗ[𝓞 K] K := (φ : V₀ →ₗ[K] K).restrictScalars (𝓞 K)
  have hφO_inj : Function.Injective φO := φ.injective
  let fa₀ : FractionalIdeal (nonZeroDivisors (𝓞 K)) K :=
    ⟨Submodule.map φO a₀, α₀, mem_nonZeroDivisors_of_ne_zero hα₀_ne, by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨β, hβ⟩ := (ha₀_sd.symm ▸ hu : u ∈ hermitianDual H₀ a₀) w₀ hw₀_mem
      exact ⟨β, by
        change algebraMap (𝓞 K) K β = α₀ • (H₀.form u w₀ / H₀.form w₀ w₀)
        rw [Algebra.smul_def, hα₀, hβ, mul_div_cancel₀ _ hw₀_form]⟩⟩
  let fM : FractionalIdeal (nonZeroDivisors (𝓞 K)) K :=
    ⟨Submodule.map φO M, (p : 𝓞 K) * α₀,
      mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero) hα₀_ne), by
      rintro _ ⟨m, hm, rfl⟩
      have hpm : (p : 𝓞 K) • m ∈ a₀ := hpM_le (Submodule.smul_mem_pointwise_smul m (p : 𝓞 K) M hm)
      obtain ⟨β, hβ⟩ := (ha₀_sd.symm ▸ hpm : (p : 𝓞 K) • m ∈ hermitianDual H₀ a₀) w₀ hw₀_mem
      exact ⟨β, by
        change algebraMap (𝓞 K) K β = ((p : 𝓞 K) * α₀) • (H₀.form m w₀ / H₀.form w₀ w₀)
        rw [Algebra.smul_def, map_mul, hα₀, hβ, ← algebraMap_smul K (p : 𝓞 K) m, H₀.form_smul_left]
        field_simp [hw₀_form]⟩⟩
  have hfa₀_le_fM : fa₀ ≤ fM := by
    intro y hy
    rcases hy with ⟨u, hu, rfl⟩
    exact ⟨u, ha₀_le_M hu, rfl⟩
  have hfa₀_ne : fa₀ ≠ 0 := fun h0 ↦ by
    have h1 : (1 : K) ∈ fa₀ :=
      ⟨w₀, hw₀_mem, by change H₀.form w₀ w₀ / H₀.form w₀ w₀ = 1; exact div_self hw₀_form⟩
    rw [h0] at h1
    exact one_ne_zero ((FractionalIdeal.mem_zero_iff (nonZeroDivisors (𝓞 K))).mp h1)
  have hfM_ne : fM ≠ 0 := fun h0 ↦ hfa₀_ne (le_antisymm (h0 ▸ hfa₀_le_fM) bot_le)
  have hJ_le_one : fa₀ * fM⁻¹ ≤ 1 := by
    rw [← inv_mul_cancel₀ hfM_ne, mul_comm fa₀ fM⁻¹]; exact mul_le_mul_right hfa₀_le_fM fM⁻¹
  let J : Ideal (𝓞 K) :=
    ((fa₀ * fM⁻¹ : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : Submodule (𝓞 K) K).comap
      (Algebra.linearMap (𝓞 K) K)
  have hJ_coe : (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = fa₀ * fM⁻¹ := by
    ext y
    rw [FractionalIdeal.mem_coeIdeal]
    exact ⟨fun ⟨r, hr, hry⟩ ↦ hry ▸ hr, fun hy ↦ by
      obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).mp (hJ_le_one hy)
      exact ⟨r, show algebraMap (𝓞 K) K r ∈ (fa₀ * fM⁻¹ : FractionalIdeal _ K) by rwa [hr], hr⟩⟩
  have haux (I : Ideal (𝓞 K)) :
      (((I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) * fM :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : Submodule (𝓞 K) K) =
      Submodule.map φO (I • M) := by
    rw [Submodule.map_smul'', FractionalIdeal.coeToSubmodule_mul,
      FractionalIdeal.coeToSubmodule_coeIdeal]
    refine le_antisymm (Submodule.mul_le.mpr fun _ ⟨r, hr, hrx⟩ y hy ↦ ?_)
      (Submodule.smul_le.mpr fun r hr y hy ↦ ?_)
    · rw [← hrx, Algebra.linearMap_apply, ← Algebra.smul_def]
      exact Submodule.smul_mem_smul hr hy
    · rw [← algebraMap_smul K r y, Algebra.smul_def]
      exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem hr) hy
  have hJM_frac : (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) * fM = fa₀ := by
    rw [hJ_coe, mul_assoc, inv_mul_cancel₀ hfM_ne, mul_one]
  have hJM_eq : J • M = a₀ := by
    have hmap_eq : Submodule.map φO (J • M) = Submodule.map φO a₀ := by
      rw [← haux J, hJM_frac]; rfl
    ext u
    exact ⟨fun hu ↦ by
        obtain ⟨v, hv, hvu⟩ := hmap_eq ▸ Submodule.mem_map_of_mem hu; exact hφO_inj hvu ▸ hv,
      fun hu ↦ by
        obtain ⟨v, hv, hvu⟩ := hmap_eq.symm ▸ Submodule.mem_map_of_mem hu; exact hφO_inj hvu ▸ hv⟩
  have hp_le_J : Ideal.span {(p : 𝓞 K)} ≤ J := by
    rw [← FractionalIdeal.coeIdeal_le_coeIdeal (K := K), hJ_coe, ← div_eq_mul_inv,
      FractionalIdeal.le_div_iff_mul_le hfM_ne]
    intro y hy
    have hy' : y ∈ Submodule.map φO ((Ideal.span {(p : 𝓞 K)}) • M) := by
      rw [← haux]; exact hy
    rw [Submodule.ideal_span_singleton_smul] at hy'
    exact Submodule.map_mono hpM_le hy'
  have hJ_ne_p : J ≠ Ideal.span {(p : 𝓞 K)} := fun hJp ↦ hpM_ne <| by
    rw [← hJM_eq, hJp, Submodule.ideal_span_singleton_smul]
  have hdisj : a0t = xa₀ ∨ 𝔭 • a0t = xa₀ ∨ 𝔭bar • a0t = xa₀ := by
    rcases ideal_eq_of_split_prime_le h𝔭_max h𝔭bar_max hne hprod hp_le_J with h | h | h | h
    · left; rw [← hM_map, show xa₀ = Submodule.map xO a₀ from rfl, ← hJM_eq, h,
        ← Ideal.one_eq_top, one_smul]
    · right; left; rw [← hM_map, ← Submodule.map_smul'', ← h, hJM_eq]
    · right; right; rw [← hM_map, ← Submodule.map_smul'', ← h, hJM_eq]
    · exact absurd h hJ_ne_p
  have hcancel : ∀ I₁ I₂ : Ideal (𝓞 K), I₁ • a0t = I₂ • a0t → I₁ = I₂ := fun I₁ I₂ heq ↦ by
    have hM12 : I₁ • M = I₂ • M := by
      ext u; have hiff : xO u ∈ I₁ • a0t ↔ xO u ∈ I₂ • a0t := by rw [heq]
      rw [← hM_map, ← Submodule.map_smul'', ← Submodule.map_smul''] at hiff
      exact ⟨fun hu ↦ by
          obtain ⟨v, hv, hvu⟩ := hiff.mp (Submodule.mem_map_of_mem hu); exact hx_inj hvu ▸ hv,
        fun hu ↦ by
          obtain ⟨v, hv, hvu⟩ := hiff.mpr (Submodule.mem_map_of_mem hu); exact hx_inj hvu ▸ hv⟩
    have hfrac : (I₁ : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) * fM =
        (I₂ : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) * fM :=
      FractionalIdeal.coeToSubmodule_injective (by dsimp only; rw [haux I₁, haux I₂, hM12])
    exact FractionalIdeal.coeIdeal_injective (mul_right_cancel₀ hfM_ne hfrac)
  refine ⟨hdisj, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    exact h𝔭_max.ne_top
      (hcancel ⊤ 𝔭 (by rw [← Ideal.one_eq_top, one_smul]; exact h1.trans h2.symm)).symm
  · rintro ⟨h1, h2⟩
    exact h𝔭bar_max.ne_top
      (hcancel ⊤ 𝔭bar (by rw [← Ideal.one_eq_top, one_smul]; exact h1.trans h2.symm)).symm
  · rintro ⟨h1, h2⟩; exact hne (hcancel 𝔭 𝔭bar (h1.trans h2.symm))

/-- **Split-prime $\mathfrak{p}$-type orthogonal splitting**: For a split prime
$(p) = \mathfrak{p}\bar{\mathfrak{p}}$ with $\sigma(\mathfrak{p}) = \bar{\mathfrak{p}}$ and a
rank-one norm-$p$ embedding $x : W_0 \to_K W$ satisfying
$\mathfrak{p} \cdot \tilde{\mathfrak{a}}_0 = x(\mathfrak{a}_0)$ for
$\tilde{\mathfrak{a}}_0 = \mathfrak{a} \cap \tilde{W}_0$ ($\tilde{W}_0 = x(W_0)$):
1. $\tilde{\mathfrak{a}}_0$ (inside $\tilde{W}_0$) is self-dual for $H|_{\tilde{W}_0}$,
2. $\mathfrak{a}' = \mathfrak{a} \cap W'$ (inside $W' = \tilde{W}_0^\perp$) is self-dual for
   $H|_{W'}$,
3. $\mathfrak{a} = \tilde{\mathfrak{a}}_0 \oplus \mathfrak{a}'$, i.e.,
   $\tilde{\mathfrak{a}}_0 \sqcup (\mathfrak{a} \cap W') = \mathfrak{a}$ and
   $\tilde{\mathfrak{a}}_0 \sqcap (\mathfrak{a} \cap W') = \bot$. -/
theorem lattice_pi_splitting
    {V₀ V : Type*} [AddCommGroup V₀] [Module K V₀] [Module (𝓞 K) V₀] [IsScalarTower (𝓞 K) K V₀]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (H₀ : HermitianSpace K σ V₀) (H : HermitianSpace K σ V) (_hσ : σ ≠ 1)
    {p : ℕ} (hp : p.Prime) {𝔭 𝔭bar : Ideal (𝓞 K)}
    (hprod : 𝔭 * 𝔭bar = Ideal.span {(p : 𝓞 K)})
    (hconj : ∀ r : 𝓞 K, r ∈ 𝔭 ↔ NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv r ∈ 𝔭bar)
    {a₀ : Submodule (𝓞 K) V₀} (ha₀_sd : IsSelfDual H₀ a₀)
    (ha₀_ne : ∃ w ∈ a₀, w ≠ 0)
    (hspan₀ : ∀ w₁ w₂ : V₀, w₁ ≠ 0 → ∃ c : K, w₂ = c • w₁)
    {a : Submodule (𝓞 K) V} (ha_sd : IsSelfDual H a)
    (x : V₀ →ₗ[K] V)
    (hx_norm : ∀ w w' : V₀, H.form (x w) (x w') = algebraMap ℚ K (p : ℚ) * H₀.form w w')
    (hpi : 𝔭 • (a ⊓ (LinearMap.range x).restrictScalars (𝓞 K)) =
      Submodule.map (x.restrictScalars (𝓞 K)) a₀) :
    let W0K : Submodule K V := LinearMap.range x
    let W'K : Submodule K V := H.orthoCompl W0K
    have hcompl : IsCompl W0K W'K := by
      obtain ⟨w₀, _, hw₀_ne⟩ := ha₀_ne
      have hw₀_form : H₀.form w₀ w₀ ≠ 0 := fun h0 ↦ hw₀_ne <| H₀.nondegenerate w₀ fun u ↦ by
        obtain ⟨c, rfl⟩ := hspan₀ w₀ u hw₀_ne; rw [H₀.form_smul_right, h0, mul_zero]
      have hW0_eq : W0K = Submodule.span K {x w₀} := by
        ext v; simp only [W0K, LinearMap.mem_range, Submodule.mem_span_singleton]
        refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ⟨c • w₀, by rw [map_smul, hc]⟩⟩
        obtain ⟨c, rfl⟩ := hspan₀ w₀ u hw₀_ne; exact ⟨c, by rw [← hu, map_smul]⟩
      have hx0 : H.form (x w₀) (x w₀) ≠ 0 := by
        rw [hx_norm]; exact mul_ne_zero
          ((map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr (Nat.cast_ne_zero.mpr hp.ne_zero))
          hw₀_form
      rw [show W'K = H.orthoCompl W0K from rfl, hW0_eq]
      exact H.isCompl_span_singleton_orthoCompl hx0
    let H0t := H.restrict W0K (H.nondegenerate_of_isCompl_orthoCompl hcompl)
    let H' := H.restrict W'K (H.nondegenerate_orthoCompl hcompl)
    let a0t : Submodule (𝓞 K) V := a ⊓ W0K.restrictScalars (𝓞 K)
    let a'V : Submodule (𝓞 K) V := a ⊓ W'K.restrictScalars (𝓞 K)
    IsSelfDual H0t (restrictLattice W0K a) ∧
    IsSelfDual H' (restrictLattice W'K a) ∧
    a0t ⊔ a'V = a ∧ a0t ⊓ a'V = ⊥ := by
  intro W0K W'K hcompl H0t H' a0t a'V
  let σO : 𝓞 K ≃+* 𝓞 K := NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have hσO_coe (r : 𝓞 K) : algebraMap (𝓞 K) K (σO r) = σ (algebraMap (𝓞 K) K r) := by
    change (σO r : K) = σ (r : K); simp [σO]
  -- Step 1: `restrictLattice W0K a` is self-dual for `H0t`.
  have hsd0 : IsSelfDual H0t (restrictLattice W0K a) := by
    apply le_antisymm
    · intro ⟨v, hvW⟩ hvdual
      change v ∈ a
      obtain ⟨w, rfl⟩ := hvW
      have h𝔭_mem : ∀ r ∈ 𝔭, r • x w ∈ 𝔭 • a0t := fun r hr ↦ by
        rw [hpi]
        refine ⟨r • w, ?_, by
          change x (r • w) = r • x w
          rw [← algebraMap_smul K r w, map_smul, algebraMap_smul]⟩
        change r • w ∈ a₀
        rw [← ha₀_sd, mem_hermitianDual_iff]; intro u hu
        have hxu : x u ∈ 𝔭 • a0t := hpi ▸ Submodule.mem_map_of_mem hu
        have hpK : algebraMap ℚ K (p : ℚ) ≠ 0 :=
          (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
        suffices hgen : ∀ z ∈ 𝔭 • a0t,
            algebraMap (𝓞 K) K r * H.form (x w) z / algebraMap ℚ K (p : ℚ) ∈
              Set.range (algebraMap (𝓞 K) K) by
          have h := hgen (x u) hxu
          rw [hx_norm w u, ← mul_assoc, mul_comm (algebraMap (𝓞 K) K r), mul_assoc,
            mul_div_cancel_left₀ _ hpK, ← H₀.form_smul_left, algebraMap_smul] at h
          exact h
        intro z hz
        refine Submodule.smul_induction_on hz (fun s hs y hy ↦ ?_) (fun z₁ z₂ h₁ h₂ ↦ ?_)
        · obtain ⟨c, hc⟩ := hvdual ⟨y, hy.2⟩ hy.1
          rw [HermitianSpace.restrict_form] at hc
          have hσs : σO s ∈ 𝔭bar := (hconj s).mp hs
          have hrs : r * σO s ∈ Ideal.span {(p : 𝓞 K)} := hprod ▸ Ideal.mul_mem_mul hr hσs
          obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hrs
          refine ⟨q * c, ?_⟩
          have h1 : H.form (x w) (s • y) = algebraMap (𝓞 K) K (σO s) * H.form (x w) y := by
            rw [← algebraMap_smul K s y, H.form_smul_right, hσO_coe]
          have hpOK : algebraMap (𝓞 K) K (p : 𝓞 K) = algebraMap ℚ K (p : ℚ) := by simp
          rw [h1, ← hc, ← mul_assoc, ← map_mul, hq, map_mul, map_mul, hpOK,
            mul_assoc, mul_div_cancel_left₀ _ hpK]
        · obtain ⟨c₁, hc₁⟩ := h₁; obtain ⟨c₂, hc₂⟩ := h₂
          exact ⟨c₁ + c₂, by rw [map_add, hc₁, hc₂, map_add, mul_add, add_div]⟩
      -- Multiply by `𝔭bar`: `p • x w ∈ (𝔭bar * 𝔭) • a0t = p • a0t`.
      have hp_in : (p : 𝓞 K) • x w ∈ (p : 𝓞 K) • a0t := by
        rw [← Submodule.ideal_span_singleton_smul, ← hprod, mul_comm, Submodule.mul_smul]
        have hmem : (p : 𝓞 K) ∈ 𝔭bar * 𝔭 := by rw [mul_comm, hprod]; exact Ideal.subset_span rfl
        refine Submodule.smul_induction_on hmem (fun s hs r hr ↦ ?_) (fun a₁ a₂ h₁ h₂ ↦ ?_)
        · rw [smul_assoc]; exact Submodule.smul_mem_smul hs (h𝔭_mem r hr)
        · rw [add_smul]; exact add_mem h₁ h₂
      obtain ⟨y, hy, hpy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ (p : 𝓞 K) a0t).mp hp_in
      have hpK : algebraMap (𝓞 K) K (p : 𝓞 K) ≠ 0 := by
        rw [show algebraMap (𝓞 K) K (p : 𝓞 K) = algebraMap ℚ K (p : ℚ) by simp]
        exact (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
      have heq : x w = y := by
        rw [← algebraMap_smul K (p : 𝓞 K) y, ← algebraMap_smul K (p : 𝓞 K) (x w)] at hpy
        exact (smul_right_injective V hpK hpy).symm
      exact heq ▸ hy.1
    · intro ⟨v, hvW⟩ hva ⟨u, huW⟩ hua
      exact (ha_sd.symm ▸ hva : v ∈ hermitianDual H a) u hua
  -- Step 2: `a = a0t ⊔ a'V` by orthogonal projection onto `W0K`.
  have hsup : a0t ⊔ a'V = a := by
    refine le_antisymm (sup_le inf_le_left inf_le_left) fun v hv ↦ ?_
    have hv_top : v ∈ W0K ⊔ W'K := hcompl.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨v₀, hv₀W, v', hv'W, rfl⟩ := Submodule.mem_sup.mp hv_top
    have hv₀_mem : (⟨v₀, hv₀W⟩ : W0K) ∈ restrictLattice W0K a := by
      rw [← hsd0, mem_hermitianDual_iff]
      rintro ⟨u, huW⟩ hua
      have horth : H.form v' u = 0 := (H.mem_orthoCompl_iff_left).mp hv'W u huW
      change H.form v₀ u ∈ Set.range (algebraMap (𝓞 K) K)
      have hadd : H.form (v₀ + v') u = H.form v₀ u := by
        rw [map_add, LinearMap.add_apply, horth, add_zero]
      rw [← hadd]
      exact (ha_sd.symm ▸ hv : v₀ + v' ∈ hermitianDual H a) u hua
    have hv'_mem : v' ∈ a := by
      have := a.sub_mem hv hv₀_mem
      simpa using this
    exact Submodule.add_mem_sup ⟨hv₀_mem, hv₀W⟩ ⟨hv'_mem, hv'W⟩
  -- Step 3: `a0t ⊓ a'V = ⊥`.
  have hinf : a0t ⊓ a'V = ⊥ := eq_bot_iff.mpr fun v ⟨⟨_, hv0⟩, ⟨_, hv'⟩⟩ ↦ by
    have : v ∈ W0K ⊓ W'K := ⟨hv0, hv'⟩
    rw [hcompl.inf_eq_bot] at this; exact this
  -- Step 4: `restrictLattice W'K a` is self-dual for `H'`.
  have hsd' : IsSelfDual H' (restrictLattice W'K a) := by
    refine le_antisymm (fun ⟨v, hvW'⟩ hvdual ↦ ?_) (fun ⟨v, _⟩ hva ⟨u, _⟩ hua ↦
      (ha_sd.symm ▸ hva : v ∈ hermitianDual H a) u hua)
    change v ∈ a; rw [← ha_sd, mem_hermitianDual_iff]; intro y hy
    rw [← hsup] at hy
    obtain ⟨y₀, hy₀, y', hy', rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add, (H.mem_orthoCompl_iff_left).mp hvW' y₀ hy₀.2, zero_add]
    exact hvdual ⟨y', hy'.2⟩ hy'.1
  exact ⟨hsd0, hsd', hsup, hinf⟩

private lemma quot_ideal_mul_equiv {A Q : Ideal (𝓞 K)} (hA_ne : A ≠ ⊥) (hQ : Q.IsMaximal) :
    Nonempty ((↥A ⧸ Submodule.comap A.subtype (Q * A)) ≃ₗ[𝓞 K] (𝓞 K ⧸ Q)) := by
  have hA_frac : (A : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr hA_ne
  have hQA_lt : Q * A < A := lt_of_le_of_ne Ideal.mul_le_right fun heq ↦ by
    have h1 : (Q : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) *
        (A : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
        1 * (A : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
      rw [one_mul, ← FractionalIdeal.coeIdeal_mul, heq]
    have hQ1 : (Q : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
        ((⊤ : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
      rw [FractionalIdeal.coeIdeal_top]; exact mul_right_cancel₀ hA_frac h1
    exact hQ.ne_top (FractionalIdeal.coeIdeal_injective hQ1)
  obtain ⟨x, hxA, hxQA⟩ := IsConcreteLE.not_le_iff_exists.mp hQA_lt.not_ge
  let subQA : Submodule (𝓞 K) ↥A := Submodule.comap A.subtype (Q * A)
  let f0 : 𝓞 K →ₗ[𝓞 K] ↥A :=
    { toFun := fun r ↦ ⟨r * x, A.mul_mem_left r hxA⟩
      map_add' := fun r₁ r₂ ↦ Subtype.ext (add_mul r₁ r₂ x)
      map_smul' := fun c r ↦ Subtype.ext (mul_assoc c r x) }
  let f : 𝓞 K →ₗ[𝓞 K] (↥A ⧸ subQA) := (Submodule.mkQ subQA).comp f0
  have hf_ker : LinearMap.ker f = Q := by
    have hQle : Q ≤ LinearMap.ker f := fun r hr ↦ by
      rw [LinearMap.mem_ker]
      exact (Submodule.Quotient.mk_eq_zero subQA).mpr (Ideal.mul_mem_mul hr hxA)
    have hne_top : LinearMap.ker f ≠ ⊤ := fun htop ↦ hxQA <| by
      have h1 : (1 : 𝓞 K) ∈ LinearMap.ker f := htop.symm ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at h1
      have h2 : (⟨(1 : 𝓞 K) * x, A.mul_mem_left 1 hxA⟩ : ↥A) ∈ subQA :=
        (Submodule.Quotient.mk_eq_zero subQA).mp h1
      simpa [subQA] using h2
    exact (hQ.eq_of_le hne_top hQle).symm
  have hf_surj : Function.Surjective f := by
    let B : Ideal (𝓞 K) := Ideal.span {x} ⊔ Q * A
    have hB_le : B ≤ A :=
      sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxA)) Ideal.mul_le_right
    have hB_eq : B = A := by
      have hBA_le : (B : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) *
          (A : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)⁻¹ ≤ 1 := by
        rw [← inv_mul_cancel₀ hA_frac,
          mul_comm (B : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)]
        exact mul_le_mul_right ((FractionalIdeal.coeIdeal_le_coeIdeal K).mpr hB_le) _
      let C : Ideal (𝓞 K) :=
        (((B : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) *
          (A : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)⁻¹ :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : Submodule (𝓞 K) K).comap
          (Algebra.linearMap (𝓞 K) K)
      have hC_coe : (C : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
          (B : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) *
          (A : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)⁻¹ := by
        ext y
        rw [FractionalIdeal.mem_coeIdeal]
        exact ⟨fun ⟨r, hr, hry⟩ ↦ hry ▸ hr, fun hy ↦ by
          obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).mp (hBA_le hy)
          exact ⟨r, show algebraMap (𝓞 K) K r ∈ (_ : FractionalIdeal _ K) by rwa [hr], hr⟩⟩
      have hQ_le_C : Q ≤ C := by
        rw [← FractionalIdeal.coeIdeal_le_coeIdeal (K := K), hC_coe, ← div_eq_mul_inv,
          FractionalIdeal.le_div_iff_mul_le hA_frac, ← FractionalIdeal.coeIdeal_mul,
          FractionalIdeal.coeIdeal_le_coeIdeal]
        exact le_sup_right
      have hQ_ne_C : Q ≠ C := fun hQC ↦ hxQA <| by
        have hCA : C * A = B := FractionalIdeal.coeIdeal_injective (K := K) <| by
          dsimp only
          rw [FractionalIdeal.coeIdeal_mul, hC_coe, mul_assoc, inv_mul_cancel₀ hA_frac, mul_one]
        rw [← hQC] at hCA
        rw [hCA]; exact (le_sup_left : Ideal.span {x} ≤ B) (Ideal.subset_span rfl)
      have hC_top : C = ⊤ := by
        by_contra hnt; exact hQ_ne_C (hQ.eq_of_le hnt hQ_le_C)
      exact FractionalIdeal.coeIdeal_injective (K := K) <| by
        have := congrArg (· * (A : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) hC_coe
        rw [hC_top, FractionalIdeal.coeIdeal_top, one_mul, mul_assoc,
          inv_mul_cancel₀ hA_frac, mul_one] at this
        exact this.symm
    intro y
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective subQA y
    have hzB : z.1 ∈ B := hB_eq.symm ▸ z.2
    obtain ⟨u, hu, v, hv, hzv⟩ := Submodule.mem_sup.mp hzB
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hu
    refine ⟨r, ?_⟩
    change Submodule.Quotient.mk (p := subQA) ⟨r * x, A.mul_mem_left r hxA⟩ =
      Submodule.Quotient.mk (p := subQA) z
    rw [Submodule.Quotient.eq]
    change r * x - z.1 ∈ Q * A
    rw [← hzv, mul_comm r x, show x * r - (x * r + v) = -v by ring]
    exact (Q * A).neg_mem hv
  exact ⟨((Submodule.quotEquivOfEq Q (LinearMap.ker f) hf_ker.symm).trans
    (LinearMap.quotKerEquivOfSurjective f hf_surj)).symm⟩

/-- For a rank-one self-dual lattice $\mathfrak{a}_0$ and a prime $p$ splitting as
$(p) = \mathfrak{p}\bar{\mathfrak{p}}$ with $|\mathcal{O}_K / \mathfrak{p}| =
|\mathcal{O}_K / \bar{\mathfrak{p}}| = p$, $\mathfrak{a}_0 / p\mathfrak{a}_0 \simeq_{\mathcal{O}_K}
\mathcal{O}_K / (p)$ has cardinality $p^2$ and $\mathfrak{a}_0 / \mathfrak{p}\mathfrak{a}_0$,
$\mathfrak{a}_0 / \bar{\mathfrak{p}}\mathfrak{a}_0$ each have cardinality $p$. -/
theorem card_quot_rankOne_split
    {V₀ : Type*} [AddCommGroup V₀] [Module K V₀] [Module (𝓞 K) V₀] [IsScalarTower (𝓞 K) K V₀]
    (H₀ : HermitianSpace K σ V₀) {p : ℕ} (_hp : p.Prime) {𝔭 𝔭bar : Ideal (𝓞 K)}
    (h𝔭_max : 𝔭.IsMaximal) (h𝔭bar_max : 𝔭bar.IsMaximal) (hne : 𝔭 ≠ 𝔭bar)
    (hprod : 𝔭 * 𝔭bar = Ideal.span {(p : 𝓞 K)})
    (hnorm𝔭 : Ideal.absNorm 𝔭 = p) (hnorm𝔭bar : Ideal.absNorm 𝔭bar = p)
    {a₀ : Submodule (𝓞 K) V₀} (ha₀_sd : IsSelfDual H₀ a₀)
    (ha₀_ne : ∃ w ∈ a₀, w ≠ 0) (hspan₀ : ∀ w₁ w₂ : V₀, w₁ ≠ 0 → ∃ c : K, w₂ = c • w₁) :
    Nonempty ((↥a₀ ⧸ Submodule.comap a₀.subtype ((p : 𝓞 K) • a₀)) ≃ₗ[𝓞 K]
      (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)})) ∧
    Nat.card (↥a₀ ⧸ Submodule.comap a₀.subtype ((p : 𝓞 K) • a₀)) = p ^ 2 ∧
    Nat.card (↥a₀ ⧸ Submodule.comap a₀.subtype (𝔭 • a₀)) = p ∧
    Nat.card (↥a₀ ⧸ Submodule.comap a₀.subtype (𝔭bar • a₀)) = p := by
  have ha₀_eq : hermitianDual H₀ a₀ = a₀ := ha₀_sd
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := ha₀_ne
  have hw₀_form : H₀.form w₀ w₀ ≠ 0 := fun h0 ↦ hw₀_ne <| H₀.nondegenerate w₀ fun u ↦ by
    obtain ⟨c, rfl⟩ := hspan₀ w₀ u hw₀_ne; rw [H₀.form_smul_right, h0, mul_zero]
  obtain ⟨α₀, hα₀⟩ := (ha₀_eq.symm ▸ hw₀_mem : w₀ ∈ hermitianDual H₀ a₀) w₀ hw₀_mem
  have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ hw₀_form (by rw [← hα₀, h0, map_zero])
  let φ : V₀ ≃ₗ[K] K := LinearEquiv.ofBijective
    { toFun := fun u ↦ H₀.form u w₀ / H₀.form w₀ w₀
      map_add' := fun u₁ u₂ ↦ by rw [map_add, LinearMap.add_apply, add_div]
      map_smul' := fun c u ↦ by
        change H₀.form (c • u) w₀ / H₀.form w₀ w₀ = c * (H₀.form u w₀ / H₀.form w₀ w₀)
        rw [H₀.form_smul_left, mul_div_assoc] }
    ⟨fun u₁ u₂ hu ↦ by
      obtain ⟨c₁, rfl⟩ := hspan₀ w₀ u₁ hw₀_ne; obtain ⟨c₂, rfl⟩ := hspan₀ w₀ u₂ hw₀_ne
      change H₀.form (c₁ • w₀) w₀ / H₀.form w₀ w₀ = H₀.form (c₂ • w₀) w₀ / H₀.form w₀ w₀ at hu
      rw [H₀.form_smul_left, H₀.form_smul_left, mul_div_cancel_right₀ _ hw₀_form,
        mul_div_cancel_right₀ _ hw₀_form] at hu; rw [hu],
     fun c ↦ ⟨c • w₀, by
      change H₀.form (c • w₀) w₀ / H₀.form w₀ w₀ = c
      rw [H₀.form_smul_left, mul_div_cancel_right₀ _ hw₀_form]⟩⟩
  let ψ : ↥a₀ →ₗ[𝓞 K] 𝓞 K :=
    { toFun := fun u ↦ ((ha₀_eq.symm ▸ u.2 : u.1 ∈ hermitianDual H₀ a₀) w₀ hw₀_mem).choose
      map_add' := fun u₁ u₂ ↦ FaithfulSMul.algebraMap_injective (𝓞 K) K <| by
        have h1 := ((ha₀_eq.symm ▸ u₁.2 : u₁.1 ∈ hermitianDual H₀ a₀) w₀ hw₀_mem).choose_spec
        have h2 := ((ha₀_eq.symm ▸ u₂.2 : u₂.1 ∈ hermitianDual H₀ a₀) w₀ hw₀_mem).choose_spec
        have h12 :=
          ((ha₀_eq.symm ▸ (u₁ + u₂).2 : (u₁ + u₂).1 ∈ hermitianDual H₀ a₀) w₀ hw₀_mem).choose_spec
        rw [map_add, h1, h2, h12]; simp only [Submodule.coe_add, map_add, LinearMap.add_apply]
      map_smul' := fun c u ↦ FaithfulSMul.algebraMap_injective (𝓞 K) K <| by
        have h1 := ((ha₀_eq.symm ▸ u.2 : u.1 ∈ hermitianDual H₀ a₀) w₀ hw₀_mem).choose_spec
        have h2 :=
          ((ha₀_eq.symm ▸ (c • u).2 : (c • u).1 ∈ hermitianDual H₀ a₀) w₀ hw₀_mem).choose_spec
        rw [RingHom.id_apply, smul_eq_mul, map_mul, h1, h2]
        change H₀.form (c • u.1) w₀ = algebraMap (𝓞 K) K c * H₀.form u.1 w₀
        rw [← algebraMap_smul K c u.1, H₀.form_smul_left] }
  have hψ_inj : Function.Injective ψ := fun u₁ u₂ h ↦ Subtype.ext <| by
    have h1 := ((ha₀_eq.symm ▸ u₁.2 : u₁.1 ∈ hermitianDual H₀ a₀) w₀ hw₀_mem).choose_spec
    have h2 := ((ha₀_eq.symm ▸ u₂.2 : u₂.1 ∈ hermitianDual H₀ a₀) w₀ hw₀_mem).choose_spec
    have hform : H₀.form u₁.1 w₀ = H₀.form u₂.1 w₀ := by
      rw [← h1, ← h2]; exact congrArg (algebraMap (𝓞 K) K) h
    exact φ.injective <| by
      change H₀.form u₁.1 w₀ / H₀.form w₀ w₀ = H₀.form u₂.1 w₀ / H₀.form w₀ w₀
      rw [hform]
  let A : Ideal (𝓞 K) := LinearMap.range ψ
  have hA_ne : A ≠ ⊥ := fun h0 ↦ hw₀_form <| by
    have hmem : ψ ⟨w₀, hw₀_mem⟩ ∈ A := LinearMap.mem_range_self ψ _
    rw [h0, Submodule.mem_bot] at hmem
    have h1 : algebraMap (𝓞 K) K (ψ ⟨w₀, hw₀_mem⟩) = H₀.form w₀ w₀ :=
      ((ha₀_eq.symm ▸ hw₀_mem : w₀ ∈ hermitianDual H₀ a₀) w₀ hw₀_mem).choose_spec
    rw [hmem, map_zero] at h1
    exact h1.symm
  let eA : ↥a₀ ≃ₗ[𝓞 K] ↥A := LinearEquiv.ofInjective ψ hψ_inj
  have hmax_quot : ∀ {Q : Ideal (𝓞 K)}, Q.IsMaximal →
      Nonempty ((↥a₀ ⧸ Submodule.comap a₀.subtype (Q • a₀)) ≃ₗ[𝓞 K] (𝓞 K ⧸ Q)) := by
    intro Q hQ
    obtain ⟨e1⟩ := quot_ideal_mul_equiv (K := K) hA_ne hQ
    have hmap_sub : Submodule.map (eA : ↥a₀ →ₗ[𝓞 K] ↥A) (Submodule.comap a₀.subtype (Q • a₀)) =
        Submodule.comap A.subtype (Q * A) := by
      have hQA_eq : Q * A = Submodule.map ψ (Submodule.comap a₀.subtype (Q • a₀)) := by
        have h2 : Q * A = Q • A := rfl
        rw [h2, show A = Submodule.map ψ ⊤ from LinearMap.range_eq_map ψ, ← Submodule.map_smul'']
        congr 1
        ext ⟨u, hu⟩
        simp only [Submodule.mem_comap, Submodule.coe_subtype]
        have htop : (Q • (⊤ : Submodule (𝓞 K) ↥a₀)) = Submodule.comap a₀.subtype (Q • a₀) := by
          apply le_antisymm
          · rw [Submodule.smul_le]; intro r hr ⟨v, hv⟩ _
            exact Submodule.smul_mem_smul hr hv
          · intro ⟨v, hv⟩ hvQ
            suffices ∀ u ∈ Q • a₀, ∃ hu : u ∈ a₀,
                (⟨u, hu⟩ : ↥a₀) ∈ Q • (⊤ : Submodule (𝓞 K) ↥a₀) by
              obtain ⟨_, hmem⟩ := this v hvQ; exact hmem
            intro u hu
            refine Submodule.smul_induction_on hu (fun r hr w hw ↦ ?_) (fun u₁ u₂ h₁ h₂ ↦ ?_)
            · exact ⟨a₀.smul_mem r hw,
                Submodule.smul_mem_smul hr (Submodule.mem_top : (⟨w, hw⟩ : ↥a₀) ∈ ⊤)⟩
            · obtain ⟨hu₁, hm₁⟩ := h₁; obtain ⟨hu₂, hm₂⟩ := h₂
              exact ⟨a₀.add_mem hu₁ hu₂, add_mem hm₁ hm₂⟩
        exact (SetLike.ext_iff.mp htop ⟨u, hu⟩)
      ext ⟨y, hyA⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
      constructor
      · rintro ⟨u, hu, huA⟩
        rw [hQA_eq]; exact ⟨u, hu, congrArg Subtype.val huA⟩
      · intro hyQA
        rw [hQA_eq] at hyQA; obtain ⟨u, hu, huy⟩ := hyQA; exact ⟨u, hu, Subtype.ext huy⟩
    exact ⟨(Submodule.Quotient.equiv _ _ eA hmap_sub).trans e1⟩
  obtain ⟨e𝔭⟩ := hmax_quot h𝔭_max
  obtain ⟨e𝔭bar⟩ := hmax_quot h𝔭bar_max
  have hcard𝔭 : Nat.card (↥a₀ ⧸ Submodule.comap a₀.subtype (𝔭 • a₀)) = p := by
    rw [Nat.card_congr e𝔭.toEquiv, ← Ideal.absNorm_eq_natCard, hnorm𝔭]
  have hcard𝔭bar : Nat.card (↥a₀ ⧸ Submodule.comap a₀.subtype (𝔭bar • a₀)) = p := by
    rw [Nat.card_congr e𝔭bar.toEquiv, ← Ideal.absNorm_eq_natCard, hnorm𝔭bar]
  let P₁ : Submodule (𝓞 K) ↥a₀ := Submodule.comap a₀.subtype (𝔭 • a₀)
  let P₂ : Submodule (𝓞 K) ↥a₀ := Submodule.comap a₀.subtype (𝔭bar • a₀)
  let Pp : Submodule (𝓞 K) ↥a₀ := Submodule.comap a₀.subtype ((p : 𝓞 K) • a₀)
  have hcop : 𝔭 ⊔ 𝔭bar = ⊤ := h𝔭_max.coprime_of_ne h𝔭bar_max hne
  have htop_mem : (1 : 𝓞 K) ∈ 𝔭 ⊔ 𝔭bar := hcop.symm ▸ Submodule.mem_top
  have hinf : P₁ ⊓ P₂ = Pp := by
    apply le_antisymm
    · intro ⟨u, hu⟩ ⟨h1, h2⟩
      change u ∈ (p : 𝓞 K) • a₀
      rw [← Submodule.ideal_span_singleton_smul, ← hprod]
      obtain ⟨r, hr, s, hs, hrs⟩ := Submodule.mem_sup.mp htop_mem
      have h1' : s • u ∈ (𝔭 * 𝔭bar) • a₀ := by
        rw [mul_comm, Submodule.mul_smul]; exact Submodule.smul_mem_smul hs h1
      have h2' : r • u ∈ (𝔭 * 𝔭bar) • a₀ := by
        rw [Submodule.mul_smul]; exact Submodule.smul_mem_smul hr h2
      rw [show u = r • u + s • u by rw [← add_smul, hrs, one_smul]]
      exact add_mem h2' h1'
    · refine le_inf (fun ⟨u, _⟩ hu ↦ ?_) (fun ⟨u, _⟩ hu ↦ ?_)
      · change u ∈ 𝔭 • a₀
        change u ∈ (p : 𝓞 K) • a₀ at hu
        rw [← Submodule.ideal_span_singleton_smul, ← hprod] at hu
        exact Submodule.smul_mono_left (Ideal.mul_le_left : 𝔭 * 𝔭bar ≤ 𝔭) hu
      · change u ∈ 𝔭bar • a₀
        change u ∈ (p : 𝓞 K) • a₀ at hu
        rw [← Submodule.ideal_span_singleton_smul, ← hprod] at hu
        exact Submodule.smul_mono_left (Ideal.mul_le_right : 𝔭 * 𝔭bar ≤ 𝔭bar) hu
  let proj : ↥a₀ →ₗ[𝓞 K] (↥a₀ ⧸ P₁) × (↥a₀ ⧸ P₂) :=
    (Submodule.mkQ P₁).prod (Submodule.mkQ P₂)
  have hker : LinearMap.ker proj = Pp := by
    rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ, hinf]
  have hsurj : Function.Surjective proj := by
    obtain ⟨r, hr, s, hs, hrs⟩ := Submodule.mem_sup.mp htop_mem
    rintro ⟨y₁, y₂⟩
    obtain ⟨u₁, rfl⟩ := Submodule.Quotient.mk_surjective _ y₁
    obtain ⟨u₂, rfl⟩ := Submodule.Quotient.mk_surjective _ y₂
    refine ⟨s • u₁ + r • u₂, Prod.ext ?_ ?_⟩
    · change Submodule.Quotient.mk (s • u₁ + r • u₂) = Submodule.Quotient.mk u₁
      rw [Submodule.Quotient.eq]
      have h1 : r • u₁ + s • u₁ = u₁ := by rw [← add_smul, hrs, one_smul]
      have hsub : s • u₁ + r • u₂ - u₁ = r • (u₂ - u₁) := by
        calc s • u₁ + r • u₂ - u₁
            = s • u₁ + r • u₂ - (r • u₁ + s • u₁) := by rw [h1]
          _ = r • u₂ - r • u₁ := by abel
          _ = r • (u₂ - u₁) := (smul_sub r u₂ u₁).symm
      rw [hsub]; exact Submodule.smul_mem_smul hr (u₂ - u₁).2
    · change Submodule.Quotient.mk (s • u₁ + r • u₂) = Submodule.Quotient.mk u₂
      rw [Submodule.Quotient.eq]
      have h1 : r • u₂ + s • u₂ = u₂ := by rw [← add_smul, hrs, one_smul]
      have hsub : s • u₁ + r • u₂ - u₂ = s • (u₁ - u₂) := by
        calc s • u₁ + r • u₂ - u₂
            = s • u₁ + r • u₂ - (r • u₂ + s • u₂) := by rw [h1]
          _ = s • u₁ - s • u₂ := by abel
          _ = s • (u₁ - u₂) := (smul_sub s u₁ u₂).symm
      rw [hsub]; exact Submodule.smul_mem_smul hs (u₁ - u₂).2
  let eProd : (↥a₀ ⧸ Pp) ≃ₗ[𝓞 K] (↥a₀ ⧸ P₁) × (↥a₀ ⧸ P₂) :=
    (Submodule.quotEquivOfEq Pp (LinearMap.ker proj) hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective proj hsurj)
  let eRing : (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}) ≃+* (𝓞 K ⧸ 𝔭) × (𝓞 K ⧸ 𝔭bar) :=
    (Ideal.quotEquivOfEq hprod.symm).trans
      (Ideal.quotientMulEquivQuotientProd 𝔭 𝔭bar (Ideal.isCoprime_iff_sup_eq.mpr hcop))
  let eRingL : (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}) ≃ₗ[𝓞 K] (𝓞 K ⧸ 𝔭) × (𝓞 K ⧸ 𝔭bar) :=
    { eRing with
      map_smul' := fun c x ↦ by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        change eRing (Ideal.Quotient.mk _ (c * y)) = c • eRing (Ideal.Quotient.mk _ y)
        rw [map_mul, map_mul]; rfl }
  let eP : (↥a₀ ⧸ Pp) ≃ₗ[𝓞 K] (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}) :=
    (eProd.trans (e𝔭.prodCongr e𝔭bar)).trans eRingL.symm
  have hcardp : Nat.card (↥a₀ ⧸ Pp) = p ^ 2 := by
    rw [Nat.card_congr eProd.toEquiv, Nat.card_prod, hcard𝔭, hcard𝔭bar, sq]
  exact ⟨⟨eP⟩, hcardp, hcard𝔭, hcard𝔭bar⟩

end SplitPrimeLattices

end UnitaryShimura
