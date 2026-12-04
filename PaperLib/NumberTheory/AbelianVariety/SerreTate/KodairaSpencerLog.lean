module

public import PaperLib.NumberTheory.AbelianVariety.SerreTate.CanonicalLift
public import PaperLib.RingTheory.FormalGroup.DieudonneModule.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.WittVector.Frobenius

/-!
# Ordinary Dieudonné Crystals, Frobenius Quotients, and Logarithmic Kodaira–Spencer Map

This module completes the Serre–Tate local moduli package by connecting Katz's bilinear
$q$-coordinates with Dieudonné slope decompositions, Frobenius quotient dynamics, the integrable
Gauss–Manin connection, and the logarithmic Kodaira–Spencer formula $KS = d\log q = dq / q$:

* **Ordinary Dieudonné crystal decomposition**: over a perfect field $k$ of characteristic $p$,
  `SlopeZeroCrystal p k ι` (slope $0$: $F = \sigma$ bijective, $V = p \sigma^{-1}$) and
  `SlopeOneCrystal p k ι` (slope $1$: $F = p \sigma$, $V = \sigma^{-1}$ bijective) assemble via
  `DieudonneModule.instProd` into `OrdinaryCrystal p k G₀`, proving $FV = VF = p$, bijectivity
  of $F$ on the étale slope-$0$ factor, and bijectivity of $V$ on the multiplicative slope-$1$
  factor.
* **Canonical Frobenius quotient ($q \mapsto q^p$)**: `frobeniusQuotientExt` pushes out a
  connected–étale extension along multiplication by $p$ on its multiplicative subgroup, inducing
  `frobeniusQuotient` on `DeformationClass G₀ A` with `qPairing_frobeniusQuotient :
  qPairing (frobeniusQuotient G) x y = (qPairing G x y) ^ p`. Iterating `FormalGmAdd.expBound p A`
  times contracts every deformation to the canonical lifting
  (`frobeniusQuotient_iterate_eq_canonicalLift`).
* **Logarithmic differential, Gauss–Manin connection, and Kodaira–Spencer map**:
  `dlogFormalGm : FormalGm A → Ω[A/Λ]` sends $u \mapsto u^{-1} \, du$, satisfying
  `dlogFormalGm_mul` and `dlogFormalGm_pow`. The Gauss–Manin connection
  `gaussManinConnection b₁ b₂ G` satisfies the Leibniz rule (`gaussManinConnection_smul`) and
  zero curvature for all commuting derivations (`gaussManinCovariantDeriv_comm`), and its
  Katz–Oda Kodaira–Spencer composite `kodairaSpencerMap b₁ b₂ G` computes
  `kodairaSpencerMap_basis_eq_dlog : kodairaSpencerMap b₁ b₂ G (Pi.single j 1) i =
  dlogFormalGm (qPairing G (b₁ i) (b₂ j))`.
* **Universal formal torus Kodaira–Spencer on $\Lambda[[t_s]]$**: `univDlogCoord` and
  `univKodairaSpencer` verify the Kronecker-delta identity with `MvPowerSeries.pderiv`
  (`univKodairaSpencer_pderiv`) and $(1 + t_s) \cdot \mathrm{KS}^{\mathrm{univ}}_s(\partial_s)
  = 1$.
-/

public section

open CategoryTheory IsLocalRing TauCeti.Deformation
open scoped TensorProduct

namespace PaperLib.SerreTate

universe u v w

/-! ### Ordinary Dieudonné Module and Slope Decomposition -/

section OrdinaryDieudonne

variable (p : ℕ) [Fact p.Prime] (k : Type v) [Field k] [CharP k p] [PerfectRing k p]

/-- Slope-$0$ (étale) Dieudonné crystal carrier $W(k)^\iota$ with $F = \sigma$ and
$V = p \sigma^{-1}$. -/
@[ext]
structure SlopeZeroCrystal (ι : Type u) : Type (max u v) where
  /-- Coordinate tuple in $W(k)^\iota$. -/
  toFun : ι → WittVector p k

/-- Slope-$1$ (multiplicative) Dieudonné crystal carrier $W(k)^\iota$ with $F = p \sigma$ and
$V = \sigma^{-1}$. -/
@[ext]
structure SlopeOneCrystal (ι : Type u) : Type (max u v) where
  /-- Coordinate tuple in $W(k)^\iota$. -/
  toFun : ι → WittVector p k

namespace SlopeZeroCrystal

variable {p k}

/-- Coordinatewise `AddCommGroup` on `SlopeZeroCrystal p k ι`. -/
noncomputable instance instAddCommGroup (ι : Type u) : AddCommGroup (SlopeZeroCrystal p k ι) where
  add x y := ⟨x.toFun + y.toFun⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toFun⟩
  sub x y := ⟨x.toFun - y.toFun⟩
  nsmul n x := ⟨n • x.toFun⟩
  zsmul n x := ⟨n • x.toFun⟩
  add_assoc _ _ _ := SlopeZeroCrystal.ext (add_assoc _ _ _)
  zero_add _ := SlopeZeroCrystal.ext (zero_add _)
  add_zero _ := SlopeZeroCrystal.ext (add_zero _)
  neg_add_cancel _ := SlopeZeroCrystal.ext (neg_add_cancel _)
  add_comm _ _ := SlopeZeroCrystal.ext (add_comm _ _)
  nsmul_zero x := SlopeZeroCrystal.ext (zero_nsmul x.toFun)
  nsmul_succ n x := SlopeZeroCrystal.ext (succ_nsmul x.toFun n)
  zsmul_zero' x := SlopeZeroCrystal.ext (SubNegMonoid.zsmul_zero' x.toFun)
  zsmul_succ' n x := SlopeZeroCrystal.ext (SubNegMonoid.zsmul_succ' n x.toFun)
  zsmul_neg' n x := SlopeZeroCrystal.ext (SubNegMonoid.zsmul_neg' n x.toFun)
  sub_eq_add_neg _ _ := SlopeZeroCrystal.ext (sub_eq_add_neg _ _)

/-- Coordinatewise `Module (WittVector p k)` on `SlopeZeroCrystal p k ι`. -/
noncomputable instance instModule (ι : Type u) :
    Module (WittVector p k) (SlopeZeroCrystal p k ι) where
  smul w x := ⟨w • x.toFun⟩
  one_smul _ := SlopeZeroCrystal.ext (one_smul _ _)
  mul_smul _ _ _ := SlopeZeroCrystal.ext (mul_smul _ _ _)
  smul_zero _ := SlopeZeroCrystal.ext (smul_zero _)
  smul_add _ _ _ := SlopeZeroCrystal.ext (smul_add _ _ _)
  add_smul _ _ _ := SlopeZeroCrystal.ext (add_smul _ _ _)
  zero_smul _ := SlopeZeroCrystal.ext (zero_smul _ _)

/-- Slope-$0$ Dieudonné module structure on `SlopeZeroCrystal p k ι` with $F = \sigma$ and
$V = p \sigma^{-1}$. -/
noncomputable instance instDieudonneModule (ι : Type u) :
    DieudonneModule p (WittVector.frobeniusEquiv p k).toRingHom (SlopeZeroCrystal p k ι) where
  frob :=
    { toFun := fun x ↦ ⟨fun i ↦ WittVector.frobeniusEquiv p k (x.toFun i)⟩
      map_add' := fun x y ↦ SlopeZeroCrystal.ext <| funext fun i ↦ map_add _ _ _
      map_smul' := fun w x ↦ SlopeZeroCrystal.ext <| funext fun i ↦ map_mul _ _ _ }
  verschiebung :=
    { toFun := fun x ↦ ⟨fun i ↦ (p : WittVector p k) * (WittVector.frobeniusEquiv p k).symm
        (x.toFun i)⟩
      map_zero' := SlopeZeroCrystal.ext <| funext fun _ ↦ by
        change (p : WittVector p k) * (WittVector.frobeniusEquiv p k).symm 0 = 0
        rw [map_zero, mul_zero]
      map_add' := fun x y ↦ SlopeZeroCrystal.ext <| funext fun i ↦ by
        change (p : WittVector p k) * (WittVector.frobeniusEquiv p k).symm
            (x.toFun i + y.toFun i) =
          (p : WittVector p k) * (WittVector.frobeniusEquiv p k).symm (x.toFun i) +
            (p : WittVector p k) * (WittVector.frobeniusEquiv p k).symm (y.toFun i)
        rw [map_add, mul_add] }
  verschiebung_smul w x := SlopeZeroCrystal.ext <| funext fun i ↦ by
    change (p : WittVector p k) * (WittVector.frobeniusEquiv p k).symm
        (WittVector.frobeniusEquiv p k w * x.toFun i) =
      w * ((p : WittVector p k) * (WittVector.frobeniusEquiv p k).symm (x.toFun i))
    rw [map_mul, (WittVector.frobeniusEquiv p k).symm_apply_apply]
    ring
  frob_verschiebung x := SlopeZeroCrystal.ext <| funext fun i ↦ by
    change WittVector.frobeniusEquiv p k
        ((p : WittVector p k) * (WittVector.frobeniusEquiv p k).symm (x.toFun i)) =
      (p : WittVector p k) * x.toFun i
    rw [map_mul, map_natCast, (WittVector.frobeniusEquiv p k).apply_symm_apply]
  verschiebung_frob x := SlopeZeroCrystal.ext <| funext fun i ↦ by
    change (p : WittVector p k) * (WittVector.frobeniusEquiv p k).symm
        (WittVector.frobeniusEquiv p k (x.toFun i)) =
      (p : WittVector p k) * x.toFun i
    rw [(WittVector.frobeniusEquiv p k).symm_apply_apply]

@[simp, grind =]
theorem frob_toFun (ι : Type u) (x : SlopeZeroCrystal p k ι) (i : ι) :
    (DieudonneModule.frob p (σ := (WittVector.frobeniusEquiv p k).toRingHom) x).toFun i =
      WittVector.frobeniusEquiv p k (x.toFun i) := by
  rfl

@[grind =]
theorem verschiebung_toFun (ι : Type u) (x : SlopeZeroCrystal p k ι) (i : ι) :
    (DieudonneModule.verschiebung p (WittVector.frobeniusEquiv p k).toRingHom x).toFun i =
      (p : WittVector p k) * (WittVector.frobeniusEquiv p k).symm (x.toFun i) := by
  rfl

/-- On a slope-$0$ (étale) Dieudonné crystal, Frobenius $F$ is bijective. -/
theorem bijective_frob (ι : Type u) :
    Function.Bijective (DieudonneModule.frob p (σ := (WittVector.frobeniusEquiv p k).toRingHom)
      (M := SlopeZeroCrystal p k ι)) := by
  constructor
  · intro x y h
    apply SlopeZeroCrystal.ext
    funext i
    have hi := congrArg (fun z : SlopeZeroCrystal p k ι ↦ z.toFun i) h
    exact (WittVector.frobeniusEquiv p k).injective hi
  · intro y
    refine ⟨⟨fun i ↦ (WittVector.frobeniusEquiv p k).symm (y.toFun i)⟩, ?_⟩
    apply SlopeZeroCrystal.ext
    funext i
    exact (WittVector.frobeniusEquiv p k).apply_symm_apply (y.toFun i)

end SlopeZeroCrystal

namespace SlopeOneCrystal

variable {p k}

/-- Coordinatewise `AddCommGroup` on `SlopeOneCrystal p k ι`. -/
noncomputable instance instAddCommGroup (ι : Type u) : AddCommGroup (SlopeOneCrystal p k ι) where
  add x y := ⟨x.toFun + y.toFun⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toFun⟩
  sub x y := ⟨x.toFun - y.toFun⟩
  nsmul n x := ⟨n • x.toFun⟩
  zsmul n x := ⟨n • x.toFun⟩
  add_assoc _ _ _ := SlopeOneCrystal.ext (add_assoc _ _ _)
  zero_add _ := SlopeOneCrystal.ext (zero_add _)
  add_zero _ := SlopeOneCrystal.ext (add_zero _)
  neg_add_cancel _ := SlopeOneCrystal.ext (neg_add_cancel _)
  add_comm _ _ := SlopeOneCrystal.ext (add_comm _ _)
  nsmul_zero x := SlopeOneCrystal.ext (zero_nsmul x.toFun)
  nsmul_succ n x := SlopeOneCrystal.ext (succ_nsmul x.toFun n)
  zsmul_zero' x := SlopeOneCrystal.ext (SubNegMonoid.zsmul_zero' x.toFun)
  zsmul_succ' n x := SlopeOneCrystal.ext (SubNegMonoid.zsmul_succ' n x.toFun)
  zsmul_neg' n x := SlopeOneCrystal.ext (SubNegMonoid.zsmul_neg' n x.toFun)
  sub_eq_add_neg _ _ := SlopeOneCrystal.ext (sub_eq_add_neg _ _)

/-- Coordinatewise `Module (WittVector p k)` on `SlopeOneCrystal p k ι`. -/
noncomputable instance instModule (ι : Type u) :
    Module (WittVector p k) (SlopeOneCrystal p k ι) where
  smul w x := ⟨w • x.toFun⟩
  one_smul _ := SlopeOneCrystal.ext (one_smul _ _)
  mul_smul _ _ _ := SlopeOneCrystal.ext (mul_smul _ _ _)
  smul_zero _ := SlopeOneCrystal.ext (smul_zero _)
  smul_add _ _ _ := SlopeOneCrystal.ext (smul_add _ _ _)
  add_smul _ _ _ := SlopeOneCrystal.ext (add_smul _ _ _)
  zero_smul _ := SlopeOneCrystal.ext (zero_smul _ _)

/-- Slope-$1$ Dieudonné module structure on `SlopeOneCrystal p k ι` with $F = p \sigma$ and
$V = \sigma^{-1}$. -/
noncomputable instance instDieudonneModule (ι : Type u) :
    DieudonneModule p (WittVector.frobeniusEquiv p k).toRingHom (SlopeOneCrystal p k ι) where
  frob :=
    { toFun := fun x ↦ ⟨fun i ↦ (p : WittVector p k) * WittVector.frobeniusEquiv p k (x.toFun i)⟩
      map_add' := fun x y ↦ SlopeOneCrystal.ext <| funext fun i ↦ by
        change (p : WittVector p k) * WittVector.frobeniusEquiv p k (x.toFun i + y.toFun i) =
          (p : WittVector p k) * WittVector.frobeniusEquiv p k (x.toFun i) +
            (p : WittVector p k) * WittVector.frobeniusEquiv p k (y.toFun i)
        rw [map_add, mul_add]
      map_smul' := fun w x ↦ SlopeOneCrystal.ext <| funext fun i ↦ by
        change (p : WittVector p k) * WittVector.frobeniusEquiv p k (w * x.toFun i) =
          WittVector.frobeniusEquiv p k w *
            ((p : WittVector p k) * WittVector.frobeniusEquiv p k (x.toFun i))
        rw [map_mul]
        ring }
  verschiebung :=
    { toFun := fun x ↦ ⟨fun i ↦ (WittVector.frobeniusEquiv p k).symm (x.toFun i)⟩
      map_zero' := SlopeOneCrystal.ext <| funext fun _ ↦ map_zero _
      map_add' := fun x y ↦ SlopeOneCrystal.ext <| funext fun i ↦ map_add _ _ _ }
  verschiebung_smul w x := SlopeOneCrystal.ext <| funext fun i ↦ by
    change (WittVector.frobeniusEquiv p k).symm (WittVector.frobeniusEquiv p k w * x.toFun i) =
      w * (WittVector.frobeniusEquiv p k).symm (x.toFun i)
    rw [map_mul, (WittVector.frobeniusEquiv p k).symm_apply_apply]
  frob_verschiebung x := SlopeOneCrystal.ext <| funext fun i ↦ by
    change (p : WittVector p k) * WittVector.frobeniusEquiv p k
        ((WittVector.frobeniusEquiv p k).symm (x.toFun i)) =
      (p : WittVector p k) * x.toFun i
    rw [(WittVector.frobeniusEquiv p k).apply_symm_apply]
  verschiebung_frob x := SlopeOneCrystal.ext <| funext fun i ↦ by
    change (WittVector.frobeniusEquiv p k).symm
        ((p : WittVector p k) * WittVector.frobeniusEquiv p k (x.toFun i)) =
      (p : WittVector p k) * x.toFun i
    rw [map_mul, map_natCast, (WittVector.frobeniusEquiv p k).symm_apply_apply]

@[simp, grind =]
theorem frob_toFun (ι : Type u) (x : SlopeOneCrystal p k ι) (i : ι) :
    (DieudonneModule.frob p (σ := (WittVector.frobeniusEquiv p k).toRingHom) x).toFun i =
      (p : WittVector p k) * WittVector.frobeniusEquiv p k (x.toFun i) := by
  rfl

@[grind =]
theorem verschiebung_toFun (ι : Type u) (x : SlopeOneCrystal p k ι) (i : ι) :
    (DieudonneModule.verschiebung p (WittVector.frobeniusEquiv p k).toRingHom x).toFun i =
      (WittVector.frobeniusEquiv p k).symm (x.toFun i) := by
  rfl

/-- On a slope-$1$ (multiplicative) Dieudonné crystal, Verschiebung $V$ is bijective. -/
theorem bijective_verschiebung (ι : Type u) :
    Function.Bijective (DieudonneModule.verschiebung p (WittVector.frobeniusEquiv p k).toRingHom
      (M := SlopeOneCrystal p k ι)) := by
  constructor
  · intro x y h
    apply SlopeOneCrystal.ext
    funext i
    have hi := congrArg (fun z : SlopeOneCrystal p k ι ↦ z.toFun i) h
    exact (WittVector.frobeniusEquiv p k).symm.injective hi
  · intro y
    refine ⟨⟨fun i ↦ WittVector.frobeniusEquiv p k (y.toFun i)⟩, ?_⟩
    apply SlopeOneCrystal.ext
    funext i
    exact (WittVector.frobeniusEquiv p k).symm_apply_apply (y.toFun i)

end SlopeOneCrystal

/-- The ordinary Dieudonné crystal $D(G_0) = D(G_0^{\mathrm{\acute{e}t}}) \times D(G_0^\circ)$
over $W(k)$, splitting into a slope-$0$ étale factor of rank $d(G_0^{\mathrm{\acute{e}t}})$ and a
slope-$1$ multiplicative factor of rank $d((G_0^\vee)^{\mathrm{\acute{e}t}})$. -/
abbrev OrdinaryCrystal (G₀ : OrdinaryBTGroup.{u} p) : Type v :=
  SlopeZeroCrystal p k (Fin G₀.etaleRank) × SlopeOneCrystal p k (Fin G₀.multRank)

/-- On `OrdinaryCrystal p k G₀`, $F \circ V = p$. -/
theorem ordinaryCrystal_frob_verschiebung (G₀ : OrdinaryBTGroup.{u} p)
    (x : OrdinaryCrystal p k G₀) :
    DieudonneModule.frob p (σ := (WittVector.frobeniusEquiv p k).toRingHom)
      (DieudonneModule.verschiebung p (WittVector.frobeniusEquiv p k).toRingHom x) =
      (p : WittVector p k) • x :=
  DieudonneModule.frob_verschiebung_apply (p := p) (σ := (WittVector.frobeniusEquiv p k).toRingHom)
    x

/-- On `OrdinaryCrystal p k G₀`, $V \circ F = p$. -/
theorem ordinaryCrystal_verschiebung_frob (G₀ : OrdinaryBTGroup.{u} p)
    (x : OrdinaryCrystal p k G₀) :
    DieudonneModule.verschiebung p (WittVector.frobeniusEquiv p k).toRingHom
      (DieudonneModule.frob p (σ := (WittVector.frobeniusEquiv p k).toRingHom) x) =
      (p : WittVector p k) • x :=
  DieudonneModule.verschiebung_frob_apply (p := p) (σ := (WittVector.frobeniusEquiv p k).toRingHom)
    x

end OrdinaryDieudonne

/-! ### Canonical Frobenius Quotient and $q \mapsto q^p$ Dynamics -/

section FrobeniusQuotient

variable {p : ℕ} [Fact p.Prime]
variable {Λ : Type*} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k] [CharP k p]

/-- Extension-level canonical Frobenius quotient: pushout of a connected–étale extension $E$ along
multiplication by $p$ on its multiplicative subgroup. -/
noncomputable def frobeniusQuotientExt {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (E : ConnectedEtaleExtension G₀ A) : ConnectedEtaleExtension G₀ A :=
  pushoutExt G₀ A ((p : ℤ_[p]) • E.extensionHom)

/-- Canonical Frobenius quotient endomorphism on Serre–Tate deformation classes:
$G \mapsto G / H_{\mathrm{can}}$ raises every Serre–Tate coordinate to the $p$-th power. -/
noncomputable def frobeniusQuotient {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G : DeformationClass G₀ A) : DeformationClass G₀ A :=
  (p : ℤ_[p]) • G

/-- The extension-level Frobenius quotient represents `frobeniusQuotient` on deformation classes. -/
@[simp, grind =]
theorem mk_frobeniusQuotientExt {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (E : ConnectedEtaleExtension G₀ A) :
    DeformationClass.mk (frobeniusQuotientExt E) = frobeniusQuotient (DeformationClass.mk E) := by
  apply DeformationClass.ext
  rw [frobeniusQuotientExt, frobeniusQuotient, DeformationClass.toExtensionHom_mk,
    extensionHom_pushoutExt, DeformationClass.toExtensionHom_smul,
    DeformationClass.toExtensionHom_mk]

/-- **Frobenius $p$-Power Law**: the canonical Frobenius quotient raises every Serre–Tate
coordinate to its $p$-th power, $q_{(G / H_{\mathrm{can}})/A}(x, y) = q_{G/A}(x, y)^p$. -/
@[simp, grind =]
theorem qPairing_frobeniusQuotient {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G : DeformationClass G₀ A) (x : G₀.EtaleTate) (y : G₀.DualEtaleTate) :
    qPairing (frobeniusQuotient G) x y = (qPairing G x y) ^ p := by
  rw [frobeniusQuotient]
  rw [← DeformationClass.ofExtensionHom_toExtensionHom ((p : ℤ_[p]) • G),
    DeformationClass.toExtensionHom_smul, qPairing_ofExtensionHom]
  conv_rhs => rw [← DeformationClass.ofExtensionHom_toExtensionHom G, qPairing_ofExtensionHom]
  change ((p : ℤ_[p]) • DeformationClass.toExtensionHom G x y).toFormalGm =
    (DeformationClass.toExtensionHom G x y).toFormalGm ^ p
  exact FormalGmAdd.toFormalGm_natCast_smul p (DeformationClass.toExtensionHom G x y)

/-- Iterating the canonical Frobenius quotient $n$ times raises every Serre–Tate coordinate to
the $p^n$-th power. -/
theorem qPairing_frobeniusQuotient_iterate {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (n : ℕ) (G : DeformationClass G₀ A) (x : G₀.EtaleTate) (y : G₀.DualEtaleTate) :
    qPairing (frobeniusQuotient^[n] G) x y = (qPairing G x y) ^ (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', qPairing_frobeniusQuotient, ih, ← pow_mul, pow_succ]

@[simp, grind =]
theorem frobeniusQuotient_canonicalLift (G₀ : OrdinaryBTGroup.{u} p) (A : ArtinLocalAlg Λ k) :
    frobeniusQuotient (canonicalLift G₀ A) = canonicalLift G₀ A := by
  apply deformationClass_ext_qPairing
  intro x y
  simp

/-- A deformation is fixed by the canonical Frobenius quotient if and only if it is the canonical
lifting. -/
theorem eq_canonicalLift_iff_frobeniusQuotient_eq {G₀ : OrdinaryBTGroup.{u} p}
    {A : ArtinLocalAlg Λ k} (G : DeformationClass G₀ A) :
    G = canonicalLift G₀ A ↔ frobeniusQuotient G = G := by
  constructor
  · rintro rfl
    exact frobeniusQuotient_canonicalLift G₀ A
  · intro h
    refine ((canonicalLift_tfae G).out 4 1).mp ?_
    rw [DeformationClass.lifts_iff_qPairing_eq]
    intro x y
    simp only [OrdinaryBTHom.frobeniusEndo_etaleMap, OrdinaryBTHom.frobeniusEndo_dualMap,
      LinearMap.id_apply, LinearMap.smul_apply]
    have hq := congrArg (fun D ↦ qPairing D x y) h
    rw [qPairing_frobeniusQuotient] at hq
    rw [qPairing_smul_right, FormalGmAdd.toFormalGm_natCast_smul,
      FormalGmAdd.toFormalGm_ofFormalGm]
    exact hq.symm

/-- Iterating the canonical Frobenius quotient `FormalGmAdd.expBound p A` times contracts every
deformation over an Artinian local $\Lambda$-algebra $A$ to the canonical lifting. -/
theorem frobeniusQuotient_iterate_eq_canonicalLift {G₀ : OrdinaryBTGroup.{u} p}
    {A : ArtinLocalAlg Λ k} (G : DeformationClass G₀ A) :
    frobeniusQuotient^[FormalGmAdd.expBound p A] G = canonicalLift G₀ A := by
  apply deformationClass_ext_qPairing
  intro x y
  rw [qPairing_frobeniusQuotient_iterate, FormalGmAdd.pow_p_expBound_eq_one, qPairing_canonicalLift]

@[simp, grind =]
theorem frobeniusQuotient_map {G₀ : OrdinaryBTGroup.{u} p} {A B : ArtinLocalAlg Λ k}
    (f : A ⟶ B) (G : DeformationClass G₀ A) :
    frobeniusQuotient (DeformationClass.map f G) =
      DeformationClass.map f (frobeniusQuotient G) := by
  apply deformationClass_ext_qPairing
  intro x y
  simp

/-- The canonical Frobenius quotient preserves principally polarized deformations. -/
theorem isPolarizedDeformation_frobeniusQuotient {G₀ : OrdinaryBTGroup.{u} p}
    (lam : PrincipalPolarization G₀) {A : ArtinLocalAlg Λ k} {G : DeformationClass G₀ A}
    (hG : IsPolarizedDeformation lam G) :
    IsPolarizedDeformation lam (frobeniusQuotient G) :=
  isPolarizedDeformation_smul lam (p : ℤ_[p]) hG

end FrobeniusQuotient

/-! ### Logarithmic Differentials, Gauss–Manin Connection, and Kodaira–Spencer Map -/

section LogarithmicDifferential

variable {Λ : Type*} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]

/-- The logarithmic Kähler differential $d\log(u) = u^{-1} \, du \in \Omega^1_{A/\Lambda}$ of a
formal multiplicative group element $u \in \widehat{\mathbb{G}}_m(A) = 1 + \mathfrak{m}_A$. -/
noncomputable def dlogFormalGm {A : ArtinLocalAlg Λ k} (u : FormalGm A) :
    KaehlerDifferential Λ A.obj.left :=
  ((u.1⁻¹ : (A.obj.left)ˣ) : A.obj.left) • KaehlerDifferential.D Λ A.obj.left (u.1 : A.obj.left)

@[simp, grind =]
theorem dlogFormalGm_one (A : ArtinLocalAlg Λ k) :
    dlogFormalGm (1 : FormalGm A) = 0 := by
  simp [dlogFormalGm]

/-- Product-to-sum homomorphism property: $d\log(u v) = d\log(u) + d\log(v)$. -/
@[simp, grind =]
theorem dlogFormalGm_mul {A : ArtinLocalAlg Λ k} (u v : FormalGm A) :
    dlogFormalGm (u * v) = dlogFormalGm u + dlogFormalGm v := by
  unfold dlogFormalGm
  have hval : ((u * v).1 : A.obj.left) = (u.1 : A.obj.left) * (v.1 : A.obj.left) := rfl
  have hinv : (((u * v).1⁻¹ : (A.obj.left)ˣ) : A.obj.left) =
      ((u.1⁻¹ : (A.obj.left)ˣ) : A.obj.left) * ((v.1⁻¹ : (A.obj.left)ˣ) : A.obj.left) := by
    change (((v.1⁻¹ * u.1⁻¹ : (A.obj.left)ˣ) : A.obj.left)) = _
    rw [Units.val_mul, mul_comm]
  rw [hval, hinv, Derivation.leibniz, smul_add, smul_smul, smul_smul]
  have hu : ((u.1⁻¹ : (A.obj.left)ˣ) : A.obj.left) * ((v.1⁻¹ : (A.obj.left)ˣ) : A.obj.left) *
      (u.1 : A.obj.left) = ((v.1⁻¹ : (A.obj.left)ˣ) : A.obj.left) := by
    calc ((u.1⁻¹ : (A.obj.left)ˣ) : A.obj.left) * ((v.1⁻¹ : (A.obj.left)ˣ) : A.obj.left) *
          (u.1 : A.obj.left)
        = (((u.1⁻¹ : (A.obj.left)ˣ) : A.obj.left) * (u.1 : A.obj.left)) *
          ((v.1⁻¹ : (A.obj.left)ˣ) : A.obj.left) := by ring
      _ = 1 * ((v.1⁻¹ : (A.obj.left)ˣ) : A.obj.left) := by rw [Units.inv_mul]
      _ = ((v.1⁻¹ : (A.obj.left)ˣ) : A.obj.left) := one_mul _
  have hv : ((u.1⁻¹ : (A.obj.left)ˣ) : A.obj.left) * ((v.1⁻¹ : (A.obj.left)ˣ) : A.obj.left) *
      (v.1 : A.obj.left) = ((u.1⁻¹ : (A.obj.left)ˣ) : A.obj.left) := by
    calc ((u.1⁻¹ : (A.obj.left)ˣ) : A.obj.left) * ((v.1⁻¹ : (A.obj.left)ˣ) : A.obj.left) *
          (v.1 : A.obj.left)
        = ((u.1⁻¹ : (A.obj.left)ˣ) : A.obj.left) *
          (((v.1⁻¹ : (A.obj.left)ˣ) : A.obj.left) * (v.1 : A.obj.left)) := by ring
      _ = ((u.1⁻¹ : (A.obj.left)ˣ) : A.obj.left) * 1 := by rw [Units.inv_mul]
      _ = ((u.1⁻¹ : (A.obj.left)ˣ) : A.obj.left) := mul_one _
  rw [hu, hv, add_comm]

@[simp, grind =]
theorem dlogFormalGm_inv {A : ArtinLocalAlg Λ k} (u : FormalGm A) :
    dlogFormalGm u⁻¹ = -dlogFormalGm u := by
  apply eq_neg_of_add_eq_zero_left
  rw [← dlogFormalGm_mul, inv_mul_cancel, dlogFormalGm_one]

@[simp, grind =]
theorem dlogFormalGm_pow {A : ArtinLocalAlg Λ k} (u : FormalGm A) (n : ℕ) :
    dlogFormalGm (u ^ n) = n • dlogFormalGm u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, dlogFormalGm_mul, ih, succ_nsmul]

@[simp, grind =]
theorem dlogFormalGm_zpow {A : ArtinLocalAlg Λ k} (u : FormalGm A) (n : ℤ) :
    dlogFormalGm (u ^ n) = n • dlogFormalGm u := by
  cases n with
  | ofNat n => simp
  | negSucc n =>
    rw [zpow_negSucc, dlogFormalGm_inv, dlogFormalGm_pow, negSucc_zsmul]

/-- Pairing a derivation $D \in \mathrm{Der}_\Lambda(A, M)$ with $d\log(u)$ evaluates to
$u^{-1} \cdot D(u)$. -/
@[simp, grind =]
theorem liftKaehlerDifferential_dlogFormalGm {A : ArtinLocalAlg Λ k}
    {M : Type*} [AddCommGroup M] [Module A.obj.left M] [Module Λ M]
    [IsScalarTower Λ A.obj.left M]
    (D : Derivation Λ A.obj.left M) (u : FormalGm A) :
    D.liftKaehlerDifferential (dlogFormalGm u) =
      ((u.1⁻¹ : (A.obj.left)ˣ) : A.obj.left) • D (u.1 : A.obj.left) := by
  rw [dlogFormalGm, map_smul, Derivation.liftKaehlerDifferential_comp_D]

/-- Additive group homomorphism $d\log : \widehat{\mathbb{G}}_m^{\mathrm{add}}(A) \to
\Omega^1_{A/\Lambda}$. -/
noncomputable def dlogFormalGmAddHom (A : ArtinLocalAlg Λ k) :
    FormalGmAdd A →+ KaehlerDifferential Λ A.obj.left where
  toFun x := dlogFormalGm x.toFormalGm
  map_zero' := by simp
  map_add' x y := by simp

end LogarithmicDifferential

section GaussManinAndKodairaSpencer

variable {p : ℕ} [Fact p.Prime]
variable {Λ : Type*} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k] [CharP k p]

/-- Intrinsic basis-free **Serre–Tate Kodaira–Spencer pairing**
$\mathrm{KS}_{G/A} : T_p(G_0^{\mathrm{\acute{e}t}}) \times T_p((G_0^\vee)^{\mathrm{\acute{e}t}})
\to \Omega^1_{A/\Lambda}$ given by $d\log q_{G/A}(x, y)$. -/
noncomputable def kodairaSpencerPairing {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G : DeformationClass G₀ A) (x : G₀.EtaleTate) (y : G₀.DualEtaleTate) :
    KaehlerDifferential Λ A.obj.left :=
  dlogFormalGm (qPairing G x y)

@[grind =]
theorem kodairaSpencerPairing_eq_dlog {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G : DeformationClass G₀ A) (x : G₀.EtaleTate) (y : G₀.DualEtaleTate) :
    kodairaSpencerPairing G x y = dlogFormalGm (qPairing G x y) := by
  rfl

@[simp, grind =]
theorem kodairaSpencerPairing_add_left {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G : DeformationClass G₀ A) (x₁ x₂ : G₀.EtaleTate) (y : G₀.DualEtaleTate) :
    kodairaSpencerPairing G (x₁ + x₂) y =
      kodairaSpencerPairing G x₁ y + kodairaSpencerPairing G x₂ y := by
  simp [kodairaSpencerPairing]

@[simp, grind =]
theorem kodairaSpencerPairing_add_right {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G : DeformationClass G₀ A) (x : G₀.EtaleTate) (y₁ y₂ : G₀.DualEtaleTate) :
    kodairaSpencerPairing G x (y₁ + y₂) =
      kodairaSpencerPairing G x y₁ + kodairaSpencerPairing G x y₂ := by
  simp [kodairaSpencerPairing]

@[simp, grind =]
theorem kodairaSpencerPairing_canonicalLift {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (x : G₀.EtaleTate) (y : G₀.DualEtaleTate) :
    kodairaSpencerPairing (canonicalLift G₀ A) x y = 0 := by
  simp [kodairaSpencerPairing]

@[simp, grind =]
theorem kodairaSpencerPairing_dualDeformation {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G : DeformationClass G₀ A) (y : G₀.dual.EtaleTate) (x : G₀.dual.DualEtaleTate) :
    kodairaSpencerPairing (dualDeformation G) y x = kodairaSpencerPairing G x y :=
  congrArg dlogFormalGm (qPairing_dualDeformation G y x)

/-- **Frobenius Scaling on Kodaira–Spencer**: the canonical Frobenius quotient scales the
Kodaira–Spencer pairing by $p$, $\mathrm{KS}_{(G / H_{\mathrm{can}})/A} = p \cdot
\mathrm{KS}_{G/A}$. -/
@[simp, grind =]
theorem kodairaSpencerPairing_frobeniusQuotient {G₀ : OrdinaryBTGroup.{u} p}
    {A : ArtinLocalAlg Λ k} (G : DeformationClass G₀ A)
    (x : G₀.EtaleTate) (y : G₀.DualEtaleTate) :
    kodairaSpencerPairing (frobeniusQuotient G) x y = p • kodairaSpencerPairing G x y := by
  rw [kodairaSpencerPairing_eq_dlog, qPairing_frobeniusQuotient, dlogFormalGm_pow,
    kodairaSpencerPairing_eq_dlog]

/-- Principally polarized deformations have symmetric Kodaira–Spencer pairings. -/
theorem kodairaSpencerPairing_polarized_symm {G₀ : OrdinaryBTGroup.{u} p}
    (lam : PrincipalPolarization G₀) {A : ArtinLocalAlg Λ k} {G : DeformationClass G₀ A}
    (hG : IsPolarizedDeformation lam G) (x y : G₀.EtaleTate) :
    kodairaSpencerPairing G x (lam.toLinearEquiv y) =
      kodairaSpencerPairing G y (lam.toLinearEquiv x) := by
  rw [kodairaSpencerPairing_eq_dlog, kodairaSpencerPairing_eq_dlog,
    (isPolarizedDeformation_iff_qPairing_symm lam G).mp hG x y]

/-- The **Gauss–Manin connection** $\nabla_G : H^1_{\mathrm{dR}}(G/A) \to H^1_{\mathrm{dR}}(G/A)
\otimes_A \Omega^1_{A/\Lambda}$ in the Hodge–Serre–Tate frame
$H^1_{\mathrm{dR}}(G/A) = (\iota_2 \to A) \times (\iota_1 \to A)$ (with $\mathrm{Fil}^1 =
(\iota_2 \to A) \times 0$), sending
$(f, g) \mapsto (j \mapsto d(f_j),\; i \mapsto d(g_i) + \sum_j f_j \, d\log q_{G/A}(b_1 i, b_2 j))$.
-/
noncomputable def gaussManinConnection {G₀ : OrdinaryBTGroup.{u} p}
    {ι₁ ι₂ : Type w} [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℤ_[p] G₀.EtaleTate)
    (b₂ : Module.Basis ι₂ ℤ_[p] G₀.DualEtaleTate)
    {A : ArtinLocalAlg Λ k} (G : DeformationClass G₀ A) :
    ((ι₂ → A.obj.left) × (ι₁ → A.obj.left)) →ₗ[Λ]
      ((ι₂ → KaehlerDifferential Λ A.obj.left) × (ι₁ → KaehlerDifferential Λ A.obj.left)) where
  toFun fg :=
    (fun j ↦ KaehlerDifferential.D Λ A.obj.left (fg.1 j),
     fun i ↦ KaehlerDifferential.D Λ A.obj.left (fg.2 i) +
       ∑ j : ι₂, fg.1 j • dlogFormalGm (qPairing G (b₁ i) (b₂ j)))
  map_add' s₁ s₂ := by
    apply Prod.ext
    · funext j; exact map_add _ _ _
    · funext i
      simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, map_add, add_smul,
        Finset.sum_add_distrib]
      abel
  map_smul' c s := by
    apply Prod.ext
    · funext j
      exact (KaehlerDifferential.D Λ A.obj.left).map_smul c (s.1 j)
    · funext i
      simp only [RingHom.id_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_add,
        Finset.smul_sum]
      rw [(KaehlerDifferential.D Λ A.obj.left).map_smul c (s.2 i)]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, mul_smul, algebraMap_smul]

/-- **Leibniz Rule for the Gauss–Manin Connection**: for every $a \in A$ and section $s = (f, g)$,
$\nabla_G(a \cdot s) = a \cdot \nabla_G(s) + (f \cdot da,\; g \cdot da)$. -/
theorem gaussManinConnection_smul {G₀ : OrdinaryBTGroup.{u} p}
    {ι₁ ι₂ : Type w} [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℤ_[p] G₀.EtaleTate)
    (b₂ : Module.Basis ι₂ ℤ_[p] G₀.DualEtaleTate)
    {A : ArtinLocalAlg Λ k} (G : DeformationClass G₀ A)
    (a : A.obj.left) (s : (ι₂ → A.obj.left) × (ι₁ → A.obj.left)) :
    gaussManinConnection b₁ b₂ G (a • s) =
      a • gaussManinConnection b₁ b₂ G s +
        (fun j ↦ s.1 j • KaehlerDifferential.D Λ A.obj.left a,
         fun i ↦ s.2 i • KaehlerDifferential.D Λ A.obj.left a) := by
  apply Prod.ext
  · funext j
    change KaehlerDifferential.D Λ A.obj.left (a * s.1 j) =
      a • KaehlerDifferential.D Λ A.obj.left (s.1 j) +
        s.1 j • KaehlerDifferential.D Λ A.obj.left a
    exact Derivation.leibniz _ _ _
  · funext i
    change KaehlerDifferential.D Λ A.obj.left (a * s.2 i) +
        ∑ j : ι₂, (a * s.1 j) • dlogFormalGm (qPairing G (b₁ i) (b₂ j)) =
      a • (KaehlerDifferential.D Λ A.obj.left (s.2 i) +
        ∑ j : ι₂, s.1 j • dlogFormalGm (qPairing G (b₁ i) (b₂ j))) +
      s.2 i • KaehlerDifferential.D Λ A.obj.left a
    rw [Derivation.leibniz, smul_add, Finset.smul_sum]
    have hsum : ∑ j : ι₂, (a * s.1 j) • dlogFormalGm (qPairing G (b₁ i) (b₂ j)) =
        ∑ j : ι₂, a • (s.1 j • dlogFormalGm (qPairing G (b₁ i) (b₂ j))) :=
      Finset.sum_congr rfl fun j _ ↦ mul_smul a (s.1 j) _
    rw [hsum]
    abel

/-- Covariant derivative $\nabla_{G, D}$ along a derivation $D \in \mathrm{Der}_\Lambda(A, A)$
obtained by contracting `gaussManinConnection b₁ b₂ G` with `D.liftKaehlerDifferential`. -/
noncomputable def gaussManinCovariantDeriv {G₀ : OrdinaryBTGroup.{u} p}
    {ι₁ ι₂ : Type w} [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℤ_[p] G₀.EtaleTate)
    (b₂ : Module.Basis ι₂ ℤ_[p] G₀.DualEtaleTate)
    {A : ArtinLocalAlg Λ k} (G : DeformationClass G₀ A)
    (D : Derivation Λ A.obj.left A.obj.left) :
    ((ι₂ → A.obj.left) × (ι₁ → A.obj.left)) →ₗ[Λ]
      ((ι₂ → A.obj.left) × (ι₁ → A.obj.left)) where
  toFun s :=
    (fun j ↦ D.liftKaehlerDifferential ((gaussManinConnection b₁ b₂ G s).1 j),
     fun i ↦ D.liftKaehlerDifferential ((gaussManinConnection b₁ b₂ G s).2 i))
  map_add' s₁ s₂ := by
    apply Prod.ext
    · funext j; simp [map_add]
    · funext i; simp [map_add]
  map_smul' c s := by
    apply Prod.ext
    · funext j; simp [map_smul]
    · funext i; simp [map_smul]

/-- Explicit coordinate formula for the Gauss–Manin covariant derivative $\nabla_{G, D}(f, g)$. -/
theorem gaussManinCovariantDeriv_apply {G₀ : OrdinaryBTGroup.{u} p}
    {ι₁ ι₂ : Type w} [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℤ_[p] G₀.EtaleTate)
    (b₂ : Module.Basis ι₂ ℤ_[p] G₀.DualEtaleTate)
    {A : ArtinLocalAlg Λ k} (G : DeformationClass G₀ A)
    (D : Derivation Λ A.obj.left A.obj.left)
    (s : (ι₂ → A.obj.left) × (ι₁ → A.obj.left)) :
    gaussManinCovariantDeriv b₁ b₂ G D s =
      (fun j ↦ D (s.1 j),
       fun i ↦ D (s.2 i) +
         ∑ j : ι₂, s.1 j *
           (((qPairing G (b₁ i) (b₂ j)).1⁻¹ : (A.obj.left)ˣ) : A.obj.left) *
           D ((qPairing G (b₁ i) (b₂ j)).1 : A.obj.left)) := by
  apply Prod.ext
  · funext j
    change D.liftKaehlerDifferential (KaehlerDifferential.D Λ A.obj.left (s.1 j)) = D (s.1 j)
    exact Derivation.liftKaehlerDifferential_comp_D D (s.1 j)
  · funext i
    change D.liftKaehlerDifferential (KaehlerDifferential.D Λ A.obj.left (s.2 i) +
        ∑ j : ι₂, s.1 j • dlogFormalGm (qPairing G (b₁ i) (b₂ j))) = _
    rw [map_add, Derivation.liftKaehlerDifferential_comp_D, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, liftKaehlerDifferential_dlogFormalGm, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Derivative of the inverse of a unit in a commutative ring: $D(u^{-1}) = -(u^{-1})^2 D(u)$. -/
private theorem derivation_unit_inv {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (D : Derivation R S S) (u : Sˣ) :
    D (u⁻¹ : Sˣ) = -((u⁻¹ : Sˣ) : S) * ((u⁻¹ : Sˣ) : S) * D (u : S) := by
  have h0 : D ((u : S) * ((u⁻¹ : Sˣ) : S)) = 0 := by
    rw [Units.mul_inv, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h0
  have h1 : ((u⁻¹ : Sˣ) : S) * ((u : S) * D ((u⁻¹ : Sˣ) : S) +
      ((u⁻¹ : Sˣ) : S) * D (u : S)) = 0 := by
    rw [h0, mul_zero]
  have h2 : D ((u⁻¹ : Sˣ) : S) + ((u⁻¹ : Sˣ) : S) * ((u⁻¹ : Sˣ) : S) * D (u : S) = 0 := by
    calc D ((u⁻¹ : Sˣ) : S) + ((u⁻¹ : Sˣ) : S) * ((u⁻¹ : Sˣ) : S) * D (u : S)
        = ((((u⁻¹ : Sˣ) : S) * (u : S)) * D ((u⁻¹ : Sˣ) : S)) +
            ((u⁻¹ : Sˣ) : S) * (((u⁻¹ : Sˣ) : S) * D (u : S)) := by
              rw [Units.inv_mul, one_mul, mul_assoc]
      _ = ((u⁻¹ : Sˣ) : S) * ((u : S) * D ((u⁻¹ : Sˣ) : S) +
            ((u⁻¹ : Sˣ) : S) * D (u : S)) := by ring
      _ = 0 := h1
  have h3 := eq_neg_of_add_eq_zero_left h2
  calc D ((u⁻¹ : Sˣ) : S)
      = -(((u⁻¹ : Sˣ) : S) * ((u⁻¹ : Sˣ) : S) * D (u : S)) := h3
    _ = -((u⁻¹ : Sˣ) : S) * ((u⁻¹ : Sˣ) : S) * D (u : S) := by ring

/-- **Integrability / Zero Curvature of the Gauss–Manin Connection**: for any two commuting
$\Lambda$-derivations $D_1, D_2 \in \mathrm{Der}_\Lambda(A, A)$, the Gauss–Manin covariant
derivatives commute: $[\nabla_{G, D_1}, \nabla_{G, D_2}] = 0$. -/
theorem gaussManinCovariantDeriv_comm {G₀ : OrdinaryBTGroup.{u} p}
    {ι₁ ι₂ : Type w} [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℤ_[p] G₀.EtaleTate)
    (b₂ : Module.Basis ι₂ ℤ_[p] G₀.DualEtaleTate)
    {A : ArtinLocalAlg Λ k} (G : DeformationClass G₀ A)
    (D₁ D₂ : Derivation Λ A.obj.left A.obj.left)
    (hcomm : ∀ a : A.obj.left, D₁ (D₂ a) = D₂ (D₁ a))
    (s : (ι₂ → A.obj.left) × (ι₁ → A.obj.left)) :
    gaussManinCovariantDeriv b₁ b₂ G D₁ (gaussManinCovariantDeriv b₁ b₂ G D₂ s) =
      gaussManinCovariantDeriv b₁ b₂ G D₂ (gaussManinCovariantDeriv b₁ b₂ G D₁ s) := by
  rw [gaussManinCovariantDeriv_apply, gaussManinCovariantDeriv_apply,
    gaussManinCovariantDeriv_apply, gaussManinCovariantDeriv_apply]
  apply Prod.ext
  · funext j
    exact hcomm (s.1 j)
  · funext i
    simp only [map_add, map_sum]
    rw [hcomm (s.2 i), add_assoc, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let u : (A.obj.left)ˣ := (qPairing G (b₁ i) (b₂ j)).1
    let qi : A.obj.left := (u⁻¹ : (A.obj.left)ˣ)
    let qv : A.obj.left := u
    have hD1_prod : D₁ (s.1 j * qi * D₂ qv) =
        s.1 j * qi * D₁ (D₂ qv) +
          (s.1 j * (-qi * qi * D₁ qv) + qi * D₁ (s.1 j)) * D₂ qv := by
      rw [Derivation.leibniz D₁ (s.1 j * qi) (D₂ qv), Derivation.leibniz D₁ (s.1 j) qi,
        derivation_unit_inv D₁ u]
      simp only [smul_eq_mul, qi, qv]
      ring
    have hD2_prod : D₂ (s.1 j * qi * D₁ qv) =
        s.1 j * qi * D₂ (D₁ qv) +
          (s.1 j * (-qi * qi * D₂ qv) + qi * D₂ (s.1 j)) * D₁ qv := by
      rw [Derivation.leibniz D₂ (s.1 j * qi) (D₁ qv), Derivation.leibniz D₂ (s.1 j) qi,
        derivation_unit_inv D₂ u]
      simp only [smul_eq_mul, qi, qv]
      ring
    change D₁ (s.1 j * qi * D₂ qv) + D₂ (s.1 j) * qi * D₁ qv =
      D₂ (s.1 j * qi * D₁ qv) + D₁ (s.1 j) * qi * D₂ qv
    rw [hD1_prod, hD2_prod, hcomm qv]
    ring

/-- The **Katz–Oda Kodaira–Spencer Map** $\mathrm{KS}_G : \mathrm{Fil}^1 H^1_{\mathrm{dR}}(G/A)
\to (H^1_{\mathrm{dR}}(G/A) / \mathrm{Fil}^1) \otimes_A \Omega^1_{A/\Lambda}$ defined as the
$A$-linear composite $\mathrm{proj}_{H^1/\mathrm{Fil}^1} \circ \nabla_G \circ
\mathrm{incl}_{\mathrm{Fil}^1}$. -/
noncomputable def kodairaSpencerMap {G₀ : OrdinaryBTGroup.{u} p}
    {ι₁ ι₂ : Type w} [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℤ_[p] G₀.EtaleTate)
    (b₂ : Module.Basis ι₂ ℤ_[p] G₀.DualEtaleTate)
    {A : ArtinLocalAlg Λ k} (G : DeformationClass G₀ A) :
    (ι₂ → A.obj.left) →ₗ[A.obj.left] (ι₁ → KaehlerDifferential Λ A.obj.left) where
  toFun f := (gaussManinConnection b₁ b₂ G (f, 0)).2
  map_add' f₁ f₂ := by
    have h := (gaussManinConnection b₁ b₂ G).map_add (f₁, (0 : ι₁ → A.obj.left)) (f₂, 0)
    simpa using congrArg Prod.snd h
  map_smul' a f := by
    have h := gaussManinConnection_smul b₁ b₂ G a (f, (0 : ι₁ → A.obj.left))
    have h2 := congrArg Prod.snd h
    funext i
    simpa using congrFun h2 i

/-- **Katz's Logarithmic Kodaira–Spencer Theorem**: on the canonical basis vector $e_j$ of
$\mathrm{Fil}^1 H^1_{\mathrm{dR}}(G/A)$, the $i$-th component of the Kodaira–Spencer map equals
the logarithmic differential $d\log q_{G/A}(b_1 i, b_2 j) \in \Omega^1_{A/\Lambda}$. -/
@[simp, grind =]
theorem kodairaSpencerMap_basis_eq_dlog {G₀ : OrdinaryBTGroup.{u} p}
    {ι₁ ι₂ : Type w} [Fintype ι₂] [DecidableEq ι₂]
    (b₁ : Module.Basis ι₁ ℤ_[p] G₀.EtaleTate)
    (b₂ : Module.Basis ι₂ ℤ_[p] G₀.DualEtaleTate)
    {A : ArtinLocalAlg Λ k} (G : DeformationClass G₀ A) (i : ι₁) (j : ι₂) :
    kodairaSpencerMap b₁ b₂ G (Pi.single j 1) i = dlogFormalGm (qPairing G (b₁ i) (b₂ j)) := by
  change KaehlerDifferential.D Λ A.obj.left 0 +
      ∑ l : ι₂, (Pi.single (M := fun _ ↦ A.obj.left) j (1 : A.obj.left) l) •
        dlogFormalGm (qPairing G (b₁ i) (b₂ l)) = _
  rw [map_zero, zero_add, Finset.sum_eq_single j]
  · simp
  · intro l _ hlj
    simp [Pi.single_eq_of_ne hlj]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- Agreement between the Katz–Oda Kodaira–Spencer map and the intrinsic Kodaira–Spencer pairing. -/
theorem kodairaSpencerPairing_eq_kodairaSpencerMap {G₀ : OrdinaryBTGroup.{u} p}
    {ι₁ ι₂ : Type w} [Fintype ι₂] [DecidableEq ι₂]
    (b₁ : Module.Basis ι₁ ℤ_[p] G₀.EtaleTate)
    (b₂ : Module.Basis ι₂ ℤ_[p] G₀.DualEtaleTate)
    {A : ArtinLocalAlg Λ k} (G : DeformationClass G₀ A) (i : ι₁) (j : ι₂) :
    kodairaSpencerPairing G (b₁ i) (b₂ j) = kodairaSpencerMap b₁ b₂ G (Pi.single j 1) i :=
  (kodairaSpencerMap_basis_eq_dlog b₁ b₂ G i j).symm

end GaussManinAndKodairaSpencer

/-! ### Universal Formal Torus Kodaira–Spencer on $\Lambda[[t_s]]$ -/

section UniversalKodairaSpencer

variable (Λ : Type u) [CommRing Λ]

/-- Universal logarithmic differential $d\log(1 + t_s) = (1 + t_s)^{-1} \, dt_s \in
\Omega^1_{\Lambda[[t_s]]/\Lambda}$ on the formal torus power series ring. -/
noncomputable def univDlogCoord (σ : Type w) (s : σ) :
    KaehlerDifferential Λ (MvPowerSeries σ Λ) :=
  (((univSerreTateCoord Λ σ s)⁻¹ : (MvPowerSeries σ Λ)ˣ) : MvPowerSeries σ Λ) •
    KaehlerDifferential.D Λ (MvPowerSeries σ Λ) (MvPowerSeries.X s)

/-- Universal identity $(1 + t_s) \cdot d\log(1 + t_s) = dt_s$ in
$\Omega^1_{\Lambda[[t_s]]/\Lambda}$. -/
@[grind =]
theorem univSerreTateCoord_smul_univDlogCoord (σ : Type w) (s : σ) :
    (univSerreTateCoord Λ σ s : MvPowerSeries σ Λ) • univDlogCoord Λ σ s =
      KaehlerDifferential.D Λ (MvPowerSeries σ Λ) (MvPowerSeries.X s) := by
  rw [univDlogCoord, smul_smul, Units.mul_inv, one_smul]

/-- Universal Kodaira–Spencer pairing evaluating $d\log(1 + t_s)$ against any derivation
$D \in \mathrm{Der}_\Lambda(\Lambda[[t_s]], M)$. -/
noncomputable def univKodairaSpencer {σ : Type w} {M : Type*} [AddCommGroup M]
    [Module (MvPowerSeries σ Λ) M] [Module Λ M] [IsScalarTower Λ (MvPowerSeries σ Λ) M]
    (s : σ) (D : Derivation Λ (MvPowerSeries σ Λ) M) : M :=
  D.liftKaehlerDifferential (univDlogCoord Λ σ s)

/-- Explicit formula: $\langle \mathrm{KS}^{\mathrm{univ}}_s, D \rangle = (1 + t_s)^{-1} \cdot
D(t_s)$. -/
@[simp, grind =]
theorem univKodairaSpencer_apply {σ : Type w} {M : Type*} [AddCommGroup M]
    [Module (MvPowerSeries σ Λ) M] [Module Λ M] [IsScalarTower Λ (MvPowerSeries σ Λ) M]
    (s : σ) (D : Derivation Λ (MvPowerSeries σ Λ) M) :
    univKodairaSpencer Λ s D =
      (((univSerreTateCoord Λ σ s)⁻¹ : (MvPowerSeries σ Λ)ˣ) : MvPowerSeries σ Λ) •
        D (MvPowerSeries.X s) := by
  rw [univKodairaSpencer, univDlogCoord, map_smul, Derivation.liftKaehlerDifferential_comp_D]

/-- **Kronecker Delta Formula for Universal Partial Derivatives**: pairing
$\mathrm{KS}^{\mathrm{univ}}_s$ with $\partial / \partial t_r$ yields
$\delta_{r, s} \cdot (1 + t_s)^{-1}$. -/
@[grind =]
theorem univKodairaSpencer_pderiv {σ : Type w} [DecidableEq σ] (r s : σ) :
    univKodairaSpencer Λ s (MvPowerSeries.pderiv r : Derivation Λ (MvPowerSeries σ Λ)
        (MvPowerSeries σ Λ)) =
      if r = s then (((univSerreTateCoord Λ σ s)⁻¹ : (MvPowerSeries σ Λ)ˣ) : MvPowerSeries σ Λ)
      else 0 := by
  rw [univKodairaSpencer_apply, smul_eq_mul, MvPowerSeries.pderiv_X]
  by_cases h : r = s
  · subst h
    simp
  · simp [h]

/-- Exact universal formula $(1 + t_s) \cdot \langle \mathrm{KS}^{\mathrm{univ}}_s,
\partial / \partial t_s \rangle = 1$ in $\Lambda[[t_s]]$. -/
@[grind =]
theorem univSerreTateCoord_mul_univKodairaSpencer_pderiv {σ : Type w} (s : σ) :
    (1 + MvPowerSeries.X s : MvPowerSeries σ Λ) *
      univKodairaSpencer Λ s (MvPowerSeries.pderiv s : Derivation Λ (MvPowerSeries σ Λ)
        (MvPowerSeries σ Λ)) = 1 := by
  classical
  rw [univKodairaSpencer_pderiv]
  simp only [↓reduceIte]
  rw [← univSerreTateCoord_val Λ σ s, Units.mul_inv]

end UniversalKodairaSpencer

section UniversalSpecialization

variable {p : ℕ} [Fact p.Prime]
variable {Λ : Type v} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k] [CharP k p]

/-- **Specialization Compatibility of Universal Kodaira–Spencer**: for any deformation
$G = \Phi(f) \in \mathrm{Def}(G_0)(A)$ classified by $f : \Lambda[[t_{i, j}]] \to A$ via
`serreTateProRepNatIso`, pairing `kodairaSpencerPairing G (b₁ i) (b₂ j)` with any derivation
$D \in \mathrm{Der}_\Lambda(A, M)$ gives $(1 + f(t_{i, j}))^{-1} \cdot D(f(t_{i, j}))$. -/
theorem liftKaehlerDifferential_kodairaSpencer_proRep {G₀ : OrdinaryBTGroup.{u} p}
    {ι₁ ι₂ : Type u} [Fintype ι₁] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℤ_[p] G₀.EtaleTate)
    (b₂ : Module.Basis ι₂ ℤ_[p] G₀.DualEtaleTate)
    (A : ArtinLocalAlg Λ k) (f : AugmentedPowerSeriesHom Λ k (ι₁ × ι₂) A)
    {M : Type*} [AddCommGroup M] [Module A.obj.left M] [Module Λ M]
    [IsScalarTower Λ A.obj.left M]
    (D : Derivation Λ A.obj.left M) (i : ι₁) (j : ι₂) :
    let G : DeformationClass G₀ A := (serreTateProRepNatIso Λ k b₁ b₂).hom.app A f
    D.liftKaehlerDifferential (kodairaSpencerPairing G (b₁ i) (b₂ j)) =
      (((qPairing G (b₁ i) (b₂ j)).1⁻¹ : (A.obj.left)ˣ) : A.obj.left) •
        D (f.toAlgHom (MvPowerSeries.X (i, j))) := by
  intro G
  rw [kodairaSpencerPairing_eq_dlog, liftKaehlerDifferential_dlogFormalGm]
  have hq : ((qPairing G (b₁ i) (b₂ j) : (A.obj.left)ˣ) : A.obj.left) =
      1 + f.toAlgHom (MvPowerSeries.X (i, j)) := by
    have h := qPairing_serreTateProRepNatIso b₁ b₂ A f i j
    rw [univSerreTateCoord_val, map_add, map_one] at h
    exact h
  rw [hq, map_add, Derivation.map_one_eq_zero, zero_add]

end UniversalSpecialization

/-! ### Non-Degenerate Witness: Rank-1 Ordinary Elliptic Deformation Torus -/

section EllipticWitness

/-- **Witness (Rank-1 Ordinary Elliptic Deformation Torus)**: for the standard rank-$1$ ordinary
elliptic Barsotti–Tate group $G_0 = \mathbb{Q}_p/\mathbb{Z}_p \oplus \mu_{p^\infty}$ over
$\mathbb{F}_p$ with base $\Lambda = W(\mathbb{F}_p)$ and universal parameter $t = X_{(0, 0)}$ on
$W(\mathbb{F}_p)[[t]]$:
1. The universal Kodaira–Spencer differential satisfies $(1 + t) \cdot
   \langle \mathrm{KS}^{\mathrm{univ}}, \partial/\partial t \rangle = 1$, i.e.,
   $\mathrm{KS}^{\mathrm{univ}} = dt / (1 + t)$;
2. The deformation tangent space has dimension $1$ over $\mathbb{F}_p$;
3. Over $A = \mathbb{F}_p[\varepsilon]/(\varepsilon^2)$, there is a unique Frobenius-lifting
   canonical CM lift `canonicalLift G₀ A`, whose Kodaira–Spencer class vanishes;
4. The canonical Frobenius quotient acts on $q$-coordinates by $q \mapsto q^p$;
5. There exists an explicit nontrivial first-order deformation $G$ over $A$ with
   $q_{G/A} = 1 + \varepsilon \neq 1$ and nonzero Kodaira–Spencer class
   $\mathrm{KS}_{G/A} \neq 0$ in $\Omega^1_{A/W(\mathbb{F}_p)}$. -/
private theorem exists_rankOne_elliptic_serreTate_witness (p : ℕ) [Fact p.Prime] :
    let := wittConstantCoeffAlgebra p (ZMod p)
    let G₀ := OrdinaryBTGroup.standard p 1 1
    let A := ArtinLocalAlg.dualNumbers (WittVector p (ZMod p)) (ZMod p)
    let b : Module.Basis (Fin 1) ℤ_[p] G₀.EtaleTate := Pi.basisFun ℤ_[p] (Fin 1)
    let b₂ : Module.Basis (Fin 1) ℤ_[p] G₀.DualEtaleTate := Pi.basisFun ℤ_[p] (Fin 1)
    (1 + MvPowerSeries.X ((0 : Fin 1), (0 : Fin 1)) :
        MvPowerSeries (Fin 1 × Fin 1) (WittVector p (ZMod p))) *
      univKodairaSpencer (WittVector p (ZMod p)) ((0 : Fin 1), (0 : Fin 1))
        (MvPowerSeries.pderiv ((0 : Fin 1), (0 : Fin 1))) = 1 ∧
    Module.finrank (ZMod p)
      (TangentSpace (deformationFunctor (WittVector p (ZMod p)) (ZMod p) G₀)) = 1 ∧
    (∃! G : DeformationClass G₀ A,
      DeformationClass.Lifts (OrdinaryBTHom.frobeniusEndo G₀) G G) ∧
    (∀ G : DeformationClass G₀ A,
      qPairing (frobeniusQuotient G) (b 0) (b₂ 0) = (qPairing G (b 0) (b₂ 0)) ^ p) ∧
    (∃ G : DeformationClass G₀ A,
      qPairing G (b 0) (b₂ 0) ≠ 1 ∧ kodairaSpencerPairing G (b 0) (b₂ 0) ≠ 0) := by
  dsimp only
  let := wittConstantCoeffAlgebra p (ZMod p)
  let G₀ := OrdinaryBTGroup.standard p 1 1
  let A := ArtinLocalAlg.dualNumbers (WittVector p (ZMod p)) (ZMod p)
  let b : Module.Basis (Fin 1) ℤ_[p] G₀.EtaleTate := Pi.basisFun ℤ_[p] (Fin 1)
  let b₂ : Module.Basis (Fin 1) ℤ_[p] G₀.DualEtaleTate := Pi.basisFun ℤ_[p] (Fin 1)
  have hks_univ :
      (1 + MvPowerSeries.X ((0 : Fin 1), (0 : Fin 1)) :
          MvPowerSeries (Fin 1 × Fin 1) (WittVector p (ZMod p))) *
        univKodairaSpencer (WittVector p (ZMod p)) ((0 : Fin 1), (0 : Fin 1))
          (MvPowerSeries.pderiv ((0 : Fin 1), (0 : Fin 1))) = 1 :=
    univSerreTateCoord_mul_univKodairaSpencer_pderiv (WittVector p (ZMod p))
      ((0 : Fin 1), (0 : Fin 1))
  have hdim : Module.finrank (ZMod p)
      (TangentSpace (deformationFunctor (WittVector p (ZMod p)) (ZMod p) G₀)) = 1 := by
    rw [finrank_tangentSpace_deformationFunctor, OrdinaryBTGroup.standard_etaleRank,
      OrdinaryBTGroup.standard_multRank]
  have hcm : ∃! G : DeformationClass G₀ A,
      DeformationClass.Lifts (OrdinaryBTHom.frobeniusEndo G₀) G G :=
    existsUnique_canonicalLift_of_frobenius G₀ A
  have hfrob : ∀ G : DeformationClass G₀ A,
      qPairing (frobeniusQuotient G) (b 0) (b₂ 0) = (qPairing G (b 0) (b₂ 0)) ^ p := fun G ↦
    qPairing_frobeniusQuotient G (b 0) (b₂ 0)
  let u : FormalGm A :=
    ((FormalGmAdd.dualNumbersAddEquiv (WittVector p (ZMod p)) (ZMod p)).symm
      (1 : ZMod p)).toFormalGm
  let G : DeformationClass G₀ A := (serreTateCoordEquiv b b₂ A).symm (fun _ ↦ u)
  have hqG : qPairing G (b 0) (b₂ 0) = u := by
    have happ := congrFun ((serreTateCoordEquiv b b₂ A).apply_symm_apply (fun _ ↦ u)) (0, 0)
    rw [serreTateCoordEquiv_apply] at happ
    exact happ
  have hu_ne : u ≠ 1 := by
    intro h
    have hval := congrArg (fun v : FormalGm A ↦ (v.1.1 : TrivSqZeroExt (ZMod p) (ZMod p)).snd) h
    rw [FormalGmAdd.dualNumbersAddEquiv_symm_val] at hval
    have hval' : ((1 : TrivSqZeroExt (ZMod p) (ZMod p)) + TrivSqZeroExt.inr 1).snd =
        (1 : TrivSqZeroExt (ZMod p) (ZMod p)).snd := hval
    rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one, TrivSqZeroExt.snd_inr, zero_add] at hval'
    exact one_ne_zero hval'
  have hks_ne : kodairaSpencerPairing G (b 0) (b₂ 0) ≠ 0 := by
    intro hzero
    let _ : Module A.obj.left (ZMod p) :=
      Module.compHom (ZMod p) A.augmentation.toRingHom
    have _ : IsScalarTower (WittVector p (ZMod p)) A.obj.left (ZMod p) := by
      refine IsScalarTower.of_algebraMap_smul fun r x ↦ ?_
      change A.augmentation (algebraMap (WittVector p (ZMod p)) _ r) * x = r • x
      rw [AlgHom.commutes]
      simp [Algebra.smul_def]
    let D : Derivation (WittVector p (ZMod p)) A.obj.left (ZMod p) :=
      { toFun := fun a ↦ (a : TrivSqZeroExt (ZMod p) (ZMod p)).snd
        map_add' := fun a b ↦
          TrivSqZeroExt.snd_add (a : TrivSqZeroExt (ZMod p) (ZMod p))
            (b : TrivSqZeroExt (ZMod p) (ZMod p))
        map_smul' := fun r a ↦ by
          let a' : TrivSqZeroExt (ZMod p) (ZMod p) := a
          rw [RingHom.id_apply]
          exact TrivSqZeroExt.snd_smul r a'
        map_one_eq_zero' := TrivSqZeroExt.snd_one (R := ZMod p) (M := ZMod p)
        leibniz' := fun a b ↦ by
          let a' : TrivSqZeroExt (ZMod p) (ZMod p) := a
          let b' : TrivSqZeroExt (ZMod p) (ZMod p) := b
          have ha : A.augmentation a = a'.fst := by
            rw [ArtinLocalAlg.augmentation_dualNumbers]
            rfl
          have hb : A.augmentation b = b'.fst := by
            rw [ArtinLocalAlg.augmentation_dualNumbers]
            rfl
          change (a' * b').snd = A.augmentation a * b'.snd + A.augmentation b * a'.snd
          rw [ha, hb, TrivSqZeroExt.snd_mul, smul_eq_mul, op_smul_eq_mul, mul_comm b'.fst] }
    have heval : D.liftKaehlerDifferential (kodairaSpencerPairing G (b 0) (b₂ 0)) = 0 := by
      rw [hzero, map_zero]
    rw [kodairaSpencerPairing_eq_dlog, hqG, liftKaehlerDifferential_dlogFormalGm] at heval
    have haug_inv : A.augmentation ((u.1⁻¹ : (A.obj.left)ˣ) : A.obj.left) = 1 :=
      FormalGm.augmentation_val u⁻¹
    have hDu : D (u.1 : A.obj.left) = 1 := by
      change (u.1.1 : TrivSqZeroExt (ZMod p) (ZMod p)).snd = 1
      rw [FormalGmAdd.dualNumbersAddEquiv_symm_val]
      change ((1 : TrivSqZeroExt (ZMod p) (ZMod p)) + TrivSqZeroExt.inr 1).snd = 1
      rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one, TrivSqZeroExt.snd_inr, zero_add]
    have h10 : A.augmentation ((u.1⁻¹ : (A.obj.left)ˣ) : A.obj.left) * D (u.1 : A.obj.left) = 0 :=
      heval
    rw [haug_inv, hDu, mul_one] at h10
    exact one_ne_zero h10
  exact ⟨hks_univ, hdim, hcm, hfrob, ⟨G, hqG.symm ▸ hu_ne, hks_ne⟩⟩

end EllipticWitness

end PaperLib.SerreTate
