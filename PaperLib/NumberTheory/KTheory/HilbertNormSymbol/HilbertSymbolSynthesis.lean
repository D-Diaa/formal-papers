module

public import PaperLib.NumberTheory.KTheory.HilbertNormSymbol.DyadicArchimedean
public import PaperLib.NumberTheory.KTheory.HilbertNormSymbol.PadicPowerResidue
public import PaperLib.NumberTheory.KTheory.HilbertNormSymbol.TamePowerSymbol

/-!
# Local Hilbert Norm Residue Symbols, Kummer Duality, and Milnor $K_2$ Synthesis

Following J. Milnor (1971), *Introduction to Algebraic K-Theory*, §11, and C. C. Moore (1968),
*Group extensions of p-adic and adelic linear groups*, *Publ. Math. IHÉS* **35**, 5–70 (§§2–4),
we synthesize the theory of $m$-th local Hilbert norm residue symbols across tamely ramified
non-archimedean local fields, the wild dyadic field $\mathbb{Q}_2$, and the archimedean local
fields $\mathbb{R}$ and $\mathbb{C}$:

1. **Axiomatic Local Norm Residue Symbols (`NormResidueSymbol`)**: characterizes a Steinberg symbol
   $s : K^\times \times K^\times \to \mu_m(K)$ whose right radical equals $(K^\times)^m$, derives
   its universal Milnor $K_2^{\mathrm{M}}(K)$ homomorphism `k2Hom`, left–right radical duality
   `radical_left`, and $m$-torsion annihilation on $K_2^{\mathrm{M}}(K)$.
2. **Nondegenerate Kummer Power-Class Pairing (`NormResidueSymbol.powerClassPairing`)**:
   descends $s$ to $K^\times / (K^\times)^m \times K^\times / (K^\times)^m \to \mu_m(K)$ and proves
   both left and right Pontryagin-style injectivity into the character group of
   $K^\times / (K^\times)^m$.
3. **Four-Regime Local Field Instantiation**: constructs canonical norm residue symbols for tamely
   ramified $p$-adic $m$-th power symbols ($m \mid p - 1$, bridged to the DVR tame power symbol),
   the wild dyadic symbol on $\mathbb{Q}_2$ ($m = 2$), the real sign symbol on $\mathbb{R}$
   ($m = 2$), and the unique Steinberg symbol on $\mathbb{C}$ ($m \ge 1$).
4. **Concrete Higher-Power Witnesses & Hypothesis Sharpness**: establishes non-$2$-torsion
   $2 \cdot \{5, 2\} \neq 0$ in $K_2^{\mathrm{M}}(\mathbb{Q}_5)$, impossibility of a cubic norm
   residue symbol on $\mathbb{Q}_5$ ($3 \nmid 5 - 1$), and failure of the Steinberg symbol axioms
   over the non-local discretely valued field $\mathbb{R}((X))$.
-/

@[expose] public section

open scoped LaurentSeries

namespace NumberTheory.KTheory.HilbertNormSymbol

open NumberTheory.KTheory

/-! ### 1. Axiomatic Local Norm Residue Symbols and Universal Milnor $K_2$ Descent -/

section AxiomaticSymbol

/-- A **local norm residue symbol** of exponent $m$ on a field $K$
(`\label{def:norm-residue-symbol}`, Milnor §11; Moore §§2–3) consists of a Steinberg symbol
$K^\times \times K^\times \to \mu_m(K)$ whose right orthogonal complement is precisely the subgroup
$(K^\times)^m$ of $m$-th powers. -/
structure NormResidueSymbol (K : Type*) [Field K] (m : ℕ) where
  /-- The underlying local norm residue pairing $K^\times \times K^\times \to \mu_m(K)$. -/
  symbol : Kˣ → Kˣ → rootsOfUnity m K
  /-- Bimultiplicativity and the Steinberg relation $s(a, 1 - a) = 1$ ($a \neq 1$). -/
  isSteinberg : TauCeti.IsSteinbergSymbol symbol
  /-- Exact right Kummer radical: $s(a, b) = 1$ for all $b$ iff $a \in (K^\times)^m$. -/
  radical_right : ∀ a : Kˣ, (∀ b : Kˣ, symbol a b = 1) ↔ ∃ c : Kˣ, c ^ m = a

namespace NormResidueSymbol

variable {K : Type*} [Field K] {m : ℕ} (D : NormResidueSymbol K m)

/-- Left multiplicativity of `D.symbol` (`\label{thm:symbol-identities-duality}`). -/
@[simp]
theorem symbol_mul_left (a₁ a₂ b : Kˣ) :
    D.symbol (a₁ * a₂) b = D.symbol a₁ b * D.symbol a₂ b :=
  D.isSteinberg.map_mul_left a₁ a₂ b

/-- Right multiplicativity of `D.symbol` (`\label{thm:symbol-identities-duality}`). -/
@[simp]
theorem symbol_mul_right (a b₁ b₂ : Kˣ) :
    D.symbol a (b₁ * b₂) = D.symbol a b₁ * D.symbol a b₂ :=
  D.isSteinberg.map_mul_right a b₁ b₂

/-- Left identity $s(1, b) = 1$ (`\label{thm:symbol-identities-duality}`). -/
@[simp]
theorem symbol_one_left (b : Kˣ) : D.symbol 1 b = 1 :=
  D.isSteinberg.map_one_left b

/-- Right identity $s(a, 1) = 1$ (`\label{thm:symbol-identities-duality}`). -/
@[simp]
theorem symbol_one_right (a : Kˣ) : D.symbol a 1 = 1 :=
  D.isSteinberg.map_one_right a

/-- Steinberg relation $s(a, 1 - a) = 1$ for $1 - a \neq 0$
(`\label{def:norm-residue-symbol}`). -/
theorem symbol_steinberg (a : Kˣ) (h : (1 : K) - a ≠ 0) :
    D.symbol a (Units.mk0 (1 - a) h) = 1 :=
  D.isSteinberg.map_steinberg a h

/-- Skew-symmetry $s(b, a) = s(a, b)^{-1}$ (`\label{thm:symbol-identities-duality}`). -/
theorem symbol_symm (a b : Kˣ) : D.symbol b a = (D.symbol a b)⁻¹ :=
  D.isSteinberg.map_symm a b

/-- Anti-diagonal identity $s(a, -a) = 1$ (`\label{thm:symbol-identities-duality}`). -/
@[simp]
theorem symbol_neg_self (a : Kˣ) : D.symbol a (-a) = 1 :=
  D.isSteinberg.map_neg_self a

/-- Diagonal identity $s(a, a) = s(a, -1)$ (`\label{thm:symbol-identities-duality}`). -/
theorem symbol_self (a : Kˣ) : D.symbol a a = D.symbol a (-1) :=
  D.isSteinberg.map_self a

/-- Vanishing on $m$-th powers in the first variable: $s(a^m, b) = 1$
(`\label{thm:symbol-identities-duality}`). -/
@[simp]
theorem symbol_pow_m_left (a b : Kˣ) : D.symbol (a ^ m) b = 1 := by
  rw [D.isSteinberg.map_pow_left]
  exact Subtype.ext ((mem_rootsOfUnity m _).mp (D.symbol a b).2)

/-- Vanishing on $m$-th powers in the second variable: $s(a, b^m) = 1$
(`\label{thm:symbol-identities-duality}`). -/
@[simp]
theorem symbol_pow_m_right (a b : Kˣ) : D.symbol a (b ^ m) = 1 := by
  rw [D.isSteinberg.map_pow_right]
  exact Subtype.ext ((mem_rootsOfUnity m _).mp (D.symbol a b).2)

/-- **Left Kummer radical duality** (`\label{thm:symbol-identities-duality}`): by skew-symmetry of
Steinberg symbols, $s(a, b) = 1$ for every $a \in K^\times$ iff $b \in (K^\times)^m$. -/
theorem radical_left (b : Kˣ) :
    (∀ a : Kˣ, D.symbol a b = 1) ↔ ∃ c : Kˣ, c ^ m = b := by
  rw [← D.radical_right b]
  constructor
  · intro h a
    rw [D.symbol_symm, h a, inv_one]
  · intro h a
    rw [D.symbol_symm, h a, inv_one]

/-- **Universal Milnor $K_2$ norm residue homomorphism**
$\mathrm{Multiplicative}(K_2^{\mathrm{M}}(K)) \to_* \mu_m(K)$ induced by `D.symbol`
(`\label{def:norm-residue-symbol}`). -/
noncomputable def k2Hom :
    Multiplicative (MilnorKTheory.MilnorKGroup K 2) →* rootsOfUnity m K :=
  (MilnorKTheory.steinbergSymbolEquiv K (rootsOfUnity m K)).symm ⟨D.symbol, D.isSteinberg⟩

/-- Explicit unfolding of `NormResidueSymbol.k2Hom`
(`\label{def:norm-residue-symbol}`). -/
theorem k2Hom_def :
    D.k2Hom =
      (MilnorKTheory.steinbergSymbolEquiv K (rootsOfUnity m K)).symm ⟨D.symbol, D.isSteinberg⟩ :=
  rfl

/-- Evaluation of `D.k2Hom` on a pure Milnor symbol $\{a, b\} \in K_2^{\mathrm{M}}(K)$
(`\label{def:norm-residue-symbol}`). -/
@[simp]
theorem k2Hom_ofAdd_symbol₂ (a b : Kˣ) :
    D.k2Hom (Multiplicative.ofAdd (MilnorKTheory.symbol₂ a b)) = D.symbol a b :=
  MilnorKTheory.steinbergSymbolEquiv_symm_apply_symbol₂ K (rootsOfUnity m K)
    ⟨D.symbol, D.isSteinberg⟩ a b

/-- **Uniqueness of the induced Milnor $K_2$ homomorphism**
(`\label{thm:symbol-identities-duality}`): any group homomorphism out of
$\mathrm{Multiplicative}(K_2^{\mathrm{M}}(K))$ agreeing with `D.symbol` on pure symbols equals
`D.k2Hom`. -/
theorem eq_k2Hom_of_symbol₂
    {φ : Multiplicative (MilnorKTheory.MilnorKGroup K 2) →* rootsOfUnity m K}
    (hφ : ∀ a b : Kˣ, φ (Multiplicative.ofAdd (MilnorKTheory.symbol₂ a b)) = D.symbol a b) :
    φ = D.k2Hom := by
  apply (MilnorKTheory.steinbergSymbolEquiv K (rootsOfUnity m K)).injective
  rw [D.k2Hom_def, Equiv.apply_symm_apply]
  apply Subtype.ext
  funext a b
  rw [MilnorKTheory.steinbergSymbolEquiv_apply]
  exact hφ a b

/-- **Annihilation of $m \cdot K_2^{\mathrm{M}}(K)$** (`\label{thm:symbol-identities-duality}`):
`D.k2Hom` kills every $m$-multiple in $K_2^{\mathrm{M}}(K)$. -/
theorem k2Hom_nsmul_m (x : MilnorKTheory.MilnorKGroup K 2) :
    D.k2Hom (Multiplicative.ofAdd (m • x)) = 1 := by
  rw [ofAdd_nsmul, map_pow]
  exact Subtype.ext ((mem_rootsOfUnity m _).mp (D.k2Hom (Multiplicative.ofAdd x)).2)

/-- **Order criterion for non-triviality in $K_2^{\mathrm{M}}(K)$**
(`\label{thm:symbol-identities-duality}`): if the multiplicative order of $s(a, b) \in \mu_m(K)$
does not divide $d$, then $d \cdot \{a, b\} \neq 0$ in $K_2^{\mathrm{M}}(K)$. -/
theorem nsmul_symbol₂_ne_zero_of_not_dvd {a b : Kˣ} {d : ℕ}
    (hd : ¬ orderOf (D.symbol a b) ∣ d) :
    d • MilnorKTheory.symbol₂ a b ≠ 0 := by
  intro h0
  have hpow : D.symbol a b ^ d = 1 := by
    have hmap := congrArg (fun x ↦ D.k2Hom (Multiplicative.ofAdd x)) h0
    rwa [ofAdd_nsmul, map_pow, D.k2Hom_ofAdd_symbol₂, ofAdd_zero, map_one] at hmap
  exact hd (orderOf_dvd_iff_pow_eq_one.mpr hpow)

/-! ### 2. Nondegenerate Kummer Power-Class Pairing -/

/-- Curried bimultiplicative homomorphism $K^\times \to_* (K^\times \to_* \mu_m(K))$ attached to
`D.symbol` (`\label{thm:kummer-power-class-pairing}`). -/
noncomputable def bilinHom : Kˣ →* (Kˣ →* rootsOfUnity m K) :=
  { toFun := fun a ↦
      { toFun := fun b ↦ D.symbol a b
        map_one' := D.symbol_one_right a
        map_mul' := D.symbol_mul_right a }
    map_one' := MonoidHom.ext D.symbol_one_left
    map_mul' := fun a₁ a₂ ↦ MonoidHom.ext (D.symbol_mul_left a₁ a₂) }

/-- Explicit unfolding of `NormResidueSymbol.bilinHom`. -/
theorem bilinHom_def (a b : Kˣ) : D.bilinHom a b = D.symbol a b :=
  rfl

/-- Evaluation of `D.bilinHom` on $(a, b)$. -/
@[simp]
theorem bilinHom_apply (a b : Kˣ) : D.bilinHom a b = D.symbol a b :=
  rfl

/-- `D.bilinHom` kills the subgroup $(K^\times)^m$ in the first variable. -/
theorem powerSubgroup_le_ker_bilinHom :
    TauCeti.powerSubgroup Kˣ m ≤ D.bilinHom.ker := by
  intro a ha
  rw [MonoidHom.mem_ker]
  obtain ⟨c, rfl⟩ := (TauCeti.mem_powerSubgroup_iff m).mp ha
  exact MonoidHom.ext (D.symbol_pow_m_left c)

/-- Left quotient descent of `D.bilinHom` to $K^\times / (K^\times)^m$. -/
noncomputable def leftPowerClassHom :
    TauCeti.powerClassQuotient Kˣ m →* (Kˣ →* rootsOfUnity m K) :=
  QuotientGroup.lift (TauCeti.powerSubgroup Kˣ m) D.bilinHom D.powerSubgroup_le_ker_bilinHom

/-- Explicit unfolding of `NormResidueSymbol.leftPowerClassHom`. -/
theorem leftPowerClassHom_def :
    D.leftPowerClassHom =
      QuotientGroup.lift (TauCeti.powerSubgroup Kˣ m) D.bilinHom
        D.powerSubgroup_le_ker_bilinHom :=
  rfl

/-- Evaluation of `D.leftPowerClassHom` on a quotient class. -/
@[simp]
theorem leftPowerClassHom_mk (a b : Kˣ) :
    D.leftPowerClassHom (QuotientGroup.mk a) b = D.symbol a b := by
  rw [D.leftPowerClassHom_def, QuotientGroup.lift_mk, D.bilinHom_apply]

/-- Right-variable $(K^\times)^m$ vanishing for `D.leftPowerClassHom`. -/
theorem powerSubgroup_le_ker_leftPowerClassHom_flip :
    TauCeti.powerSubgroup Kˣ m ≤ D.leftPowerClassHom.flip.ker := by
  intro b hb
  rw [MonoidHom.mem_ker]
  obtain ⟨c, rfl⟩ := (TauCeti.mem_powerSubgroup_iff m).mp hb
  apply MonoidHom.ext
  intro q
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  simp only [MonoidHom.flip_apply, D.leftPowerClassHom_mk, MonoidHom.one_apply,
    D.symbol_pow_m_right]

/-- **Factored Kummer power-class pairing** on $K^\times / (K^\times)^m$ into $\mu_m(K)$
(`\label{thm:kummer-power-class-pairing}`). -/
noncomputable def powerClassPairing :
    TauCeti.powerClassQuotient Kˣ m →*
      TauCeti.powerClassQuotient Kˣ m →* rootsOfUnity m K :=
  (QuotientGroup.lift (TauCeti.powerSubgroup Kˣ m)
    D.leftPowerClassHom.flip
    D.powerSubgroup_le_ker_leftPowerClassHom_flip).flip

/-- Explicit unfolding of `NormResidueSymbol.powerClassPairing`. -/
theorem powerClassPairing_def :
    D.powerClassPairing =
      (QuotientGroup.lift (TauCeti.powerSubgroup Kˣ m)
        D.leftPowerClassHom.flip
        D.powerSubgroup_le_ker_leftPowerClassHom_flip).flip :=
  rfl

/-- Evaluation of `D.powerClassPairing` on Kummer classes $[a], [b] \in K^\times / (K^\times)^m$
(`\label{thm:kummer-power-class-pairing}`). -/
@[simp]
theorem powerClassPairing_mk (a b : Kˣ) :
    D.powerClassPairing (QuotientGroup.mk a) (QuotientGroup.mk b) = D.symbol a b := by
  rw [D.powerClassPairing_def, MonoidHom.flip_apply, QuotientGroup.lift_mk,
    MonoidHom.flip_apply, D.leftPowerClassHom_mk]

/-- Left nondegeneracy of `D.powerClassPairing` (`\label{thm:kummer-power-class-pairing}`). -/
theorem powerClassPairing_eq_one_forall_iff (x : TauCeti.powerClassQuotient Kˣ m) :
    (∀ y : TauCeti.powerClassQuotient Kˣ m, D.powerClassPairing x y = 1) ↔ x = 1 := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  rw [QuotientGroup.eq_one_iff, TauCeti.mem_powerSubgroup_iff, ← D.radical_right a]
  constructor
  · intro h b
    rw [← D.powerClassPairing_mk]
    exact h (QuotientGroup.mk b)
  · intro h y
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    rw [D.powerClassPairing_mk]
    exact h b

/-- Right nondegeneracy of `D.powerClassPairing` (`\label{thm:kummer-power-class-pairing}`). -/
theorem powerClassPairing_eq_one_forall_left_iff (y : TauCeti.powerClassQuotient Kˣ m) :
    (∀ x : TauCeti.powerClassQuotient Kˣ m, D.powerClassPairing x y = 1) ↔ y = 1 := by
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  rw [QuotientGroup.eq_one_iff, TauCeti.mem_powerSubgroup_iff, ← D.radical_left b]
  constructor
  · intro h a
    rw [← D.powerClassPairing_mk]
    exact h (QuotientGroup.mk a)
  · intro h x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    rw [D.powerClassPairing_mk]
    exact h a

/-- **Pontryagin-style left injectivity of Kummer power-class duality**
(`\label{thm:kummer-power-class-pairing}`): `D.powerClassPairing` embeds $K^\times / (K^\times)^m$
injectively into $\mathrm{Hom}(K^\times / (K^\times)^m, \mu_m(K))$. -/
theorem powerClassPairing_injective : Function.Injective D.powerClassPairing := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro x hx
  rw [MonoidHom.mem_ker, MonoidHom.ext_iff] at hx
  exact Subgroup.mem_bot.mpr ((D.powerClassPairing_eq_one_forall_iff x).mp hx)

/-- **Pontryagin-style right injectivity of Kummer power-class duality**
(`\label{thm:kummer-power-class-pairing}`). -/
theorem powerClassPairing_flip_injective : Function.Injective D.powerClassPairing.flip := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro y hy
  rw [MonoidHom.mem_ker, MonoidHom.ext_iff] at hy
  exact Subgroup.mem_bot.mpr ((D.powerClassPairing_eq_one_forall_left_iff y).mp hy)

end NormResidueSymbol

end AxiomaticSymbol

/-! ### 3. Synthesis Across Tame $p$-adic, Wild Dyadic, and Archimedean Local Fields -/

section FourRegimes

/-- **Regime 1 — Tamely ramified $p$-adic $m$-th Hilbert norm residue symbol**
(`\label{thm:four-regime-norm-residue}`): for any prime $p$ and $m \ge 1$ with $m \mid p - 1$,
`PadicPowerResidue.padicHilbertNormSymbol` forms a local norm residue symbol on $\mathbb{Q}_p$. -/
noncomputable def padicNormResidueSymbol (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) : NormResidueSymbol ℚ_[p] m where
  symbol := PadicPowerResidue.padicHilbertNormSymbol p m hm
  isSteinberg := PadicPowerResidue.isSteinbergSymbol_padicHilbertNormSymbol p m hm
  radical_right := PadicPowerResidue.padicHilbertNormSymbol_eq_one_forall_iff_exists_pow p m hm

/-- Explicit unfolding of `padicNormResidueSymbol`. -/
theorem padicNormResidueSymbol_def (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) :
    (padicNormResidueSymbol p m hm).symbol =
      PadicPowerResidue.padicHilbertNormSymbol p m hm :=
  rfl

/-- `padicNormResidueSymbol.k2Hom` agrees identically with `PadicPowerResidue.padicHilbertK2Hom`. -/
theorem padicNormResidueSymbol_k2Hom_eq (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) :
    (padicNormResidueSymbol p m hm).k2Hom = PadicPowerResidue.padicHilbertK2Hom p m hm :=
  rfl

/-- Surjectivity of `K₂ᴹ(ℚ_p) → μ_m(ℚ_p)` for $m \mid p - 1$
(`\label{thm:four-regime-norm-residue}`). -/
theorem padicNormResidueSymbol_k2Hom_surjective (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) :
    Function.Surjective (padicNormResidueSymbol p m hm).k2Hom :=
  PadicPowerResidue.padicHilbertK2Hom_surjective p m hm

/-- Exact compatibility between `padicNormResidueSymbol` (`PadicPowerResidue`) and the general DVR
tame power symbol (`TamePowerSymbol.padicTamePowerSymbol`) under mod-$p$ reduction of roots of
unity (`\label{thm:four-regime-norm-residue}`). -/
theorem padicRootsOfUnityEquiv_padicNormResidueSymbol_eq_tamePowerSymbol
    (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m] (hm : m ∣ p - 1) (a b : ℚ_[p]ˣ) :
    PadicPowerResidue.padicRootsOfUnityEquiv p m hm
        ((padicNormResidueSymbol p m hm).symbol a b) =
      ((PadicInt.residueField (p := p)).toMulEquiv.restrictRootsOfUnity m)
        (TamePowerSymbol.padicTamePowerSymbol p m hm a b) := by
  let _ : Fintype (IsLocalRing.ResidueField ℤ_[p]) := TamePowerSymbol.padicResidueFintype p
  rw [padicNormResidueSymbol_def, PadicPowerResidue.padicRootsOfUnityEquiv_padicHilbertNormSymbol]
  apply Subtype.ext
  apply Units.ext
  simp only [PadicPowerResidue.coe_zmodUnitsToRootsOfUnity,
    MulEquiv.restrictRootsOfUnity_coe_apply, TamePowerSymbol.padicTamePowerSymbol_def,
    TamePowerSymbol.tamePowerSymbol_def, TamePowerSymbol.coe_finiteFieldPowerResidueHom_apply,
    TamePowerSymbol.card_padicResidueFintype, PadicPowerResidue.padicTameZMod_def,
    Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_ofClass, RingEquiv.toMulEquiv_eq_coe,
    RingEquiv.coe_toMulEquiv, RingHom.toMonoidHom_eq_coe, map_pow]
  rfl

/-- Quadratic specialization ($m = 2$, odd prime $p$): `padicNormResidueSymbol p 2` agrees with
`TauCeti.hilbertSymbol` on $\mathbb{Q}_p^\times$ (`\label{thm:four-regime-norm-residue}`). -/
theorem padicNormResidueSymbol_two_eq_hilbertSymbol (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (a b : ℚ_[p]ˣ) :
    (padicNormResidueSymbol p 2 (PadicPowerResidue.two_dvd_pred_of_prime_ne_two p hp)).symbol a b =
      PadicPowerResidue.intUnitsToRootsOfUnityTwo p (TauCeti.hilbertSymbol a b) :=
  PadicPowerResidue.padicHilbertNormSymbol_two_eq_hilbertSymbol p hp a b

/-- **Regime 2 — Wild dyadic quadratic Hilbert norm residue symbol on $\mathbb{Q}_2$**
(`\label{thm:four-regime-norm-residue}`). -/
noncomputable def dyadicNormResidueSymbol : NormResidueSymbol ℚ_[2] 2 where
  symbol := DyadicArchimedean.dyadicHilbertNormSymbol
  isSteinberg := DyadicArchimedean.isSteinbergSymbol_dyadicHilbertNormSymbol
  radical_right := DyadicArchimedean.forall_dyadicHilbertNormSymbol_eq_one_iff_exists_sq

/-- Explicit unfolding of `dyadicNormResidueSymbol`. -/
theorem dyadicNormResidueSymbol_def :
    dyadicNormResidueSymbol.symbol = DyadicArchimedean.dyadicHilbertNormSymbol :=
  rfl

/-- Surjectivity of the wild dyadic Milnor $K_2$ homomorphism
$K_2^{\mathrm{M}}(\mathbb{Q}_2) \to \mu_2(\mathbb{Q}_2)$
(`\label{thm:four-regime-norm-residue}`). -/
theorem dyadicNormResidueSymbol_k2Hom_surjective :
    Function.Surjective dyadicNormResidueSymbol.k2Hom :=
  DyadicArchimedean.dyadicHilbertK2Hom_surjective

/-- **Regime 3 — Real archimedean quadratic Hilbert norm residue symbol on $\mathbb{R}$**
(`\label{thm:four-regime-norm-residue}`). -/
noncomputable def realNormResidueSymbol : NormResidueSymbol ℝ 2 where
  symbol := DyadicArchimedean.realHilbertNormSymbol
  isSteinberg := DyadicArchimedean.isSteinbergSymbol_realHilbertNormSymbol
  radical_right := DyadicArchimedean.forall_realHilbertNormSymbol_eq_one_iff_exists_sq

/-- Explicit unfolding of `realNormResidueSymbol`. -/
theorem realNormResidueSymbol_def :
    realNormResidueSymbol.symbol = DyadicArchimedean.realHilbertNormSymbol :=
  rfl

/-- Surjectivity of the real archimedean Milnor $K_2$ homomorphism
$K_2^{\mathrm{M}}(\mathbb{R}) \to \mu_2(\mathbb{R})$ (`\label{thm:four-regime-norm-residue}`). -/
theorem realNormResidueSymbol_k2Hom_surjective :
    Function.Surjective realNormResidueSymbol.k2Hom :=
  DyadicArchimedean.realHilbertK2Hom_surjective

/-- **Regime 4 — Complex archimedean $m$-th Hilbert norm residue symbol on $\mathbb{C}$**
(`\label{thm:four-regime-norm-residue}`). -/
def complexNormResidueSymbol (m : ℕ) [NeZero m] : NormResidueSymbol ℂ m where
  symbol := DyadicArchimedean.complexHilbertNormSymbol m
  isSteinberg := DyadicArchimedean.isSteinbergSymbol_complexHilbertNormSymbol m
  radical_right := DyadicArchimedean.forall_complexHilbertNormSymbol_eq_one_iff_exists_pow m

/-- Explicit unfolding of `complexNormResidueSymbol`. -/
theorem complexNormResidueSymbol_def (m : ℕ) [NeZero m] :
    (complexNormResidueSymbol m).symbol = DyadicArchimedean.complexHilbertNormSymbol m :=
  rfl

/-- Uniqueness of the complex local norm residue symbol for any $m \ge 1$
(`\label{thm:four-regime-norm-residue}`). -/
theorem eq_complexNormResidueSymbol (m : ℕ) [NeZero m] (D : NormResidueSymbol ℂ m) :
    D = complexNormResidueSymbol m := by
  cases D with
  | mk sym hs hrad =>
    have hsym : sym = DyadicArchimedean.complexHilbertNormSymbol m :=
      DyadicArchimedean.eq_complexHilbertNormSymbol_of_isSteinbergSymbol m hs
    subst hsym
    rfl

end FourRegimes

/-! ### 4. Concrete Higher-Power Witnesses and Hypothesis Sharpness -/

section WitnessesAndSharpness

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- Non-$2$-torsion witness in $K_2^{\mathrm{M}}(\mathbb{Q}_5)$ via the quartic norm residue symbol
$(p, m) = (5, 4)$ (`\label{prop:hilbert-norm-sharpness}`): $2 \cdot \{5, 2\} \neq 0$. -/
theorem two_nsmul_symbol₂_five_two_ne_zero :
    2 • MilnorKTheory.symbol₂ (PadicPowerResidue.padicPrimeUnit 5)
      (Units.mk0 (2 : ℚ_[5]) two_ne_zero) ≠ 0 :=
  PadicPowerResidue.two_nsmul_symbol₂_five_two_ne_zero

/-- Cubic witness on $\mathbb{Q}_7$ (`\label{prop:hilbert-norm-sharpness}`):
$(7, 3)_{\mathbb{Q}_7, 3} \neq 1$. -/
theorem padicNormResidueSymbol_seven_three_ne_one :
    (padicNormResidueSymbol 7 3 (by decide)).symbol (PadicPowerResidue.padicPrimeUnit 7)
      (Units.mk0 (3 : ℚ_[7]) (by norm_num)) ≠ 1 :=
  PadicPowerResidue.padicHilbertNormSymbol_seven_three_prime_three_ne_one

/-- Valuation obstruction: the uniformizer $5 \in \mathbb{Q}_5^\times$ is not a cube in
$\mathbb{Q}_5^\times$ (`\label{prop:hilbert-norm-sharpness}`). -/
theorem not_exists_pow_three_eq_five_padic :
    ¬ ∃ c : ℚ_[5]ˣ, c ^ 3 = PadicPowerResidue.padicPrimeUnit 5 := by
  rintro ⟨c, hc⟩
  have hval := congrArg (TauCeti.dvrAddVal ℤ_[5]) hc
  rw [← zpow_natCast c 3, TauCeti.dvrAddVal_zpow, PadicPowerResidue.padicPrimeUnit_def,
    TauCeti.dvrAddVal_irreducible ℤ_[5] PadicInt.irreducible_p] at hval
  omega

/-- **Sharpness of $\mu_m \subset K$ (`IsEmpty` form, `\label{prop:hilbert-norm-sharpness}`)**:
since $3 \nmid 5 - 1$, $\mu_3(\mathbb{Q}_5) = \{1\}$ cannot detect non-cubes such as
$5 \in \mathbb{Q}_5^\times$, so `NormResidueSymbol ℚ_[5] 3` is empty. -/
theorem isEmpty_normResidueSymbol_padic_five_three :
    IsEmpty (NormResidueSymbol ℚ_[5] 3) := by
  refine ⟨fun D ↦ ?_⟩
  let _ : Subsingleton (rootsOfUnity 3 ℚ_[5]) :=
    PadicPowerResidue.subsingleton_rootsOfUnity_three_padic_five
  have hall : ∀ b : ℚ_[5]ˣ, D.symbol (PadicPowerResidue.padicPrimeUnit 5) b = 1 :=
    fun b ↦ Subsingleton.elim _ _
  exact not_exists_pow_three_eq_five_padic
    ((D.radical_right (PadicPowerResidue.padicPrimeUnit 5)).mp hall)

/-- **Sharpness of $\mu_m \subset K$ (`¬ Nonempty` form, `\label{prop:hilbert-norm-sharpness}`)**:
no local norm residue symbol of exponent $3$ exists on $\mathbb{Q}_5$. -/
theorem not_exists_normResidueSymbol_padic_five_three :
    ¬ Nonempty (NormResidueSymbol ℚ_[5] 3) :=
  not_nonempty_iff.mpr isEmpty_normResidueSymbol_padic_five_three

/-- **Sharpness of local compactness / finite residue field**
(`\label{prop:hilbert-norm-sharpness}`): over the non-local discretely valued field
$\mathbb{R}((X))$ with infinite residue field $\mathbb{R}$, the $\mu_2$-valued quadratic Hilbert
pairing is **not** a Steinberg symbol. -/
theorem not_isSteinbergSymbol_laurentSeries_real :
    ¬ TauCeti.IsSteinbergSymbol
      (fun a b : ℝ⸨X⸩ˣ ↦
        DyadicArchimedean.intUnitsEquivRootsOfUnityTwo ℝ⸨X⸩ (TauCeti.hilbertSymbol a b)) :=
  DyadicArchimedean.not_isSteinbergSymbol_laurentSeries_real

end WitnessesAndSharpness

end NumberTheory.KTheory.HilbertNormSymbol
