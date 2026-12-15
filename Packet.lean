import FurtherBounds

/-! Basic scalar and coordinate data used for the last comparison. -/
noncomputable section
namespace Gerzon.SpanBounds
open Matrix Finset Gerzon.Geometry
variable {ι : Type} [Fintype ι] {d r t : ℕ} {q k M β N α T ℓ z : ℝ}
  {v : ι → Vec d} {y : ι → Vec r} {u : ι → Vec t}
  {L : Fin r → ℝ}

def dot (a b : ι → ℝ) := ∑ i,a i*b i
def levers (u : ι → Vec t) (i : ι) := ip (u i) (u i)
def evals (y : ι → Vec r) (v w : Vec r) (i : ι) := ip (y i) v*ip (y i) w
def test (β : ℝ) (y : ι → Vec r) (v w : Vec r) :=
  ip v v*ip w w/2+ip v w^2-(∑ i,evals y v w i^2)/β
def adjust (q β : ℝ) (y : ι → Vec r) (u : ι → Vec t) (v w : Vec r) :=
  2*(∑ i,evals y v w i)*dot (evals y v w) (levers u)/(q*β^2)

def cost (q β α : ℝ) (L : Fin r → ℝ) (a : Fin r) := q*(α-L a)/β
def value (D : Fin r → ℝ) (w : Vec r) := ∑ a,D a*w a^2
def basisVector (a : Fin r) : Vec r := fun b => if b=a then 1 else 0
def radius (q R z : ℝ) := if z≤q then 8*q else 1000000*q^2/Real.sqrt R

structure Packet (q k M β N α T ℓ z : ℝ) (v : ι → Vec d)
    (y : ι → Vec r) (u : ι → Vec t) (L : Fin r → ℝ) : Prop
    extends Frame q k M β N α T v where
  hm' : (r:ℝ)=M
  hr : (10:ℝ)^30*q ≤ M-k
  hs : splitGram v y u
  hL : ∀ a b, (∑ i,y i a*y i b)=if a=b then L a else 0
  hL0 : ∀ a,0 ≤ L a
  hLu : ∀ a,L a ≤ ℓ
  hcross : ∀ a b,(∑ i,y i a*u i b)=0
  hu : ∀ a b, a ≠ b → (∑ i,u i a*u i b)=0
  hw : ∀ i, value L (y i) + (∑ j,ip (u i) (u j)^2) = T
  hl : ℓ=α+α*β*k/(N*T)
  hz : 0<z
  hza : z ≤ α
  hzt : (∑ i,ip (u i) (u i))=z
  hz' : 4096*z ≤ ℓ
  hp : ∀ i,ip (u i) (u i) ≤ 16/q
  hp2 : (∑ i,ip (u i) (u i)^2) ≤ 16*z/q
  hcost : ∀ a,|cost q β α L a| ≤ radius q (M-k) z

end Gerzon.SpanBounds
