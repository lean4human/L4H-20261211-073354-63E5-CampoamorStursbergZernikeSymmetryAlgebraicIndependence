import Mathlib

open MvPolynomial
open scoped BigOperators

noncomputable def ZernikeIndependenceTarget.q (i : Fin 2) : Module.End ℂ (MvPolynomial (Fin 2) ℂ) :=
  LinearMap.mulLeft ℂ (X i)

noncomputable def ZernikeIndependenceTarget.p (i : Fin 2) : Module.End ℂ (MvPolynomial (Fin 2) ℂ) :=
  (-Complex.I) • (pderiv i).toLinearMap

noncomputable def ZernikeIndependenceTarget.dot : Module.End ℂ (MvPolynomial (Fin 2) ℂ) :=
  ZernikeIndependenceTarget.q 0 * ZernikeIndependenceTarget.p 0 +
    ZernikeIndependenceTarget.q 1 * ZernikeIndependenceTarget.p 1

noncomputable def ZernikeIndependenceTarget.angularMomentum :
    Module.End ℂ (MvPolynomial (Fin 2) ℂ) :=
  ZernikeIndependenceTarget.q 0 * ZernikeIndependenceTarget.p 1 -
    ZernikeIndependenceTarget.q 1 * ZernikeIndependenceTarget.p 0

noncomputable def ZernikeIndependenceTarget.hamiltonian (N : ℕ) (γ : ℕ → ℂ) :
    Module.End ℂ (MvPolynomial (Fin 2) ℂ) :=
  ZernikeIndependenceTarget.p 0 ^ 2 + ZernikeIndependenceTarget.p 1 ^ 2 +
    ∑ k ∈ Finset.Icc 1 N, γ k • ZernikeIndependenceTarget.dot ^ k

noncomputable def ZernikeIndependenceTarget.monomial (a b c d : ℕ) :
    Module.End ℂ (MvPolynomial (Fin 2) ℂ) :=
  ZernikeIndependenceTarget.q 0 ^ a * ZernikeIndependenceTarget.q 1 ^ b *
    ZernikeIndependenceTarget.p 0 ^ c * ZernikeIndependenceTarget.p 1 ^ d

noncomputable def ZernikeIndependenceTarget.corrections (N : ℕ) :
    Submodule ℂ (Module.End ℂ (MvPolynomial (Fin 2) ℂ)) :=
  Submodule.span ℂ {A | ∃ a b c d : ℕ,
    a + b = c + d ∧ 1 ≤ a + b + c + d ∧ a + b + c + d ≤ 2 * N ∧
    A = ZernikeIndependenceTarget.monomial a b c d}

def ZernikeIndependenceTarget.IsSymmetry (N : ℕ) (γ : ℕ → ℂ)
    (base T : Module.End ℂ (MvPolynomial (Fin 2) ℂ)) : Prop :=
  T - base ∈ ZernikeIndependenceTarget.corrections N ∧
    T * ZernikeIndependenceTarget.hamiltonian N γ -
      ZernikeIndependenceTarget.hamiltonian N γ * T = 0

def ZernikeIndependenceTarget.OrderedIndependent
    (H C T : Module.End ℂ (MvPolynomial (Fin 2) ℂ)) : Prop :=
  LinearIndependent ℂ
    (fun e : ℕ × ℕ × ℕ => H ^ e.1 * C ^ e.2.1 * T ^ e.2.2)

def wishpool_target_prop : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ γ : ℕ → ℂ,
    (∀ k : ℕ, 1 ≤ k → k ≤ N → (γ k).im = 0 ∨ (γ k).re = 0) →
    ∀ T U : Module.End ℂ (MvPolynomial (Fin 2) ℂ),
      ZernikeIndependenceTarget.IsSymmetry N γ
        (ZernikeIndependenceTarget.p 1 ^ 2) T →
      ZernikeIndependenceTarget.IsSymmetry N γ
        (ZernikeIndependenceTarget.p 0 ^ 2) U →
      ZernikeIndependenceTarget.OrderedIndependent
        (ZernikeIndependenceTarget.hamiltonian N γ)
        ZernikeIndependenceTarget.angularMomentum T ∧
      ZernikeIndependenceTarget.OrderedIndependent
        (ZernikeIndependenceTarget.hamiltonian N γ)
        ZernikeIndependenceTarget.angularMomentum U
