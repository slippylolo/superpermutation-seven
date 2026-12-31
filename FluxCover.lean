import ZipAdvanced
import FluxKeys
namespace Seven.PositiveBridge.High.Flux
theorem complete : covered (Std.HashSet.ofList collection) :=
  Zip.fromCover (show Zip.wideCover (Std.HashSet.ofList collection) from by native_decide)
end Seven.PositiveBridge.High.Flux
