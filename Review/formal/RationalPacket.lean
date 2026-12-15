import Review.formal.GaussTransform
import Review.formal.RootApprox

/-!
# Rational data for scalar Fourier transformations
-/
namespace ECDLP.Gauss
open ECDLP.Numerics DLog.RationalInput

structure QPacket (ι : Type) where
  H : Matrix ι ι Pair
  a : ι → ℚ
  b : ι → ℚ
  c : ℚ

namespace QPacket
variable {ι : Type}

noncomputable def val (s : QPacket ι) : Packet ι where
  H := s.H.map value
  a i := s.a i
  b i := s.b i
  c := s.c

end QPacket
end ECDLP.Gauss
